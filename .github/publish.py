"""Publish every paper to shishirpai.com. Run by .github/workflows/publish.yml on a push to main.

A paper is any paper/<name>.tex with \\begin{document} and a built PDF beside it (main.tex pairs
with paper.pdf). Its title, abstract and date come from the TeX. A project's catalog.json adds
the Lean and review fields for the results it lists; supplements without a catalog entry get only
what the TeX and the folder give.

Each PDF and figure goes to R2 under its content hash, so a published version never changes and
an old link keeps working. Then math/catalog.json, which the site reads at build time, gets the
new entries, and the site's deploy hook starts a rebuild.

Needs CLOUDFLARE_API_TOKEN (R2 write on shishirpai-media), CLOUDFLARE_ACCOUNT_ID and
SITE_DEPLOY_HOOK in the environment, and pdftotext (Poppler) to resolve \\ref in an abstract.
With --dry-run it prints the catalog and uploads nothing.
"""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unicodedata
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parent.parent
# Site order. A paper id taken by an earlier project gets the later project's name as a prefix.
PROJECTS = ["odd-polygon-hulls", "groemer-disks", "math-sprint"]
# Catalog fields that groemer-disks names differently from the other two projects.
RENAME = {
    "groemer-disks": {"source": "problem", "question": "location", "status": "formalized",
                      "lean": "toolchain", "entry": "lean", "review": "review_notes", "note": "paper"},
}
# Fields the site reads. Anything else in a project catalog stays in the repository.
FIELDS = ["id", "project", "parent", "title", "subtitle", "date", "authors", "subject", "keywords",
          "question", "summary", "abstract", "result", "headline", "problem", "problem_title",
          "problem_author", "location", "review", "formalized", "excluded", "license", "paper",
          "source", "figure", "figure_alt", "lean", "theorem", "audit", "review_notes", "examples",
          "toolchain", "mathlib", "folder", "doi"]
LINKS = ("source", "lean", "audit", "review_notes")
BUCKET = "shishirpai-media"
MEDIA = "https://media.shishirpai.com"
SITE = "https://shishirpai.com"
# IndexNow (Bing, Yandex, Seznam and the engines that read them). The key is public on purpose:
# the site serves it at /<key>.txt to prove it owns the host.
INDEXNOW_KEY = "7d37f1422ac3cff32ca1b2d6d2a0e9a9"
REPO = "https://github.com/mgpai22/math"
IMMUTABLE = "public, max-age=31536000, immutable"
DRY = "--dry-run" in sys.argv
ACCENTS = {'"': "\u0308", "'": "\u0301", "`": "\u0300", "^": "\u0302", "~": "\u0303", "c": "\u0327"}


def put(key, path, content_type, cache):
    print(f"put {key} ({path.stat().st_size} bytes)", file=sys.stderr)
    if DRY:
        return
    subprocess.run(
        ["npx", "--yes", "wrangler@4", "r2", "object", "put", f"{BUCKET}/{key}",
         "--file", str(path), "--content-type", content_type,
         "--cache-control", cache, "--remote"],
        check=True,
    )


def upload(rid, path, content_type):
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    key = f"math/{rid}/{digest[:16]}{path.suffix}"
    put(key, path, content_type, IMMUTABLE)
    return {"url": f"{MEDIA}/{key}", "sha256": digest, "bytes": len(data)}


def arg(tex, command):
    """The brace-balanced argument of the first \\command{...}, or None."""
    start = tex.find("\\" + command + "{")
    if start < 0:
        return None
    i = start + len(command) + 1  # the opening brace
    depth = 0
    for j in range(i, len(tex)):
        depth += {"{": 1, "}": -1}.get(tex[j], 0)
        if depth == 0:
            return tex[i + 1:j]
    raise ValueError(f"unbalanced \\{command}")


def plain(text, tex, pdf):
    """Abstract or title TeX as the site writes it: prose in Unicode, math left in $...$."""
    keys = re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", tex)
    text = re.sub(r"~?\\cite\{([^}]+)\}",
                  lambda m: " [" + ", ".join(str(keys.index(k.strip()) + 1) for k in m[1].split(",")) + "]",
                  text)
    if "\\ref{" in text:
        # The number LaTeX printed: find the words just before the reference in the PDF's first page.
        page = " ".join(subprocess.run(["pdftotext", "-l", "1", str(pdf), "-"], capture_output=True,
                                       text=True, check=True).stdout.split())

        def ref(m):
            before = " ".join(text[:m.start()].replace("~", " ").split()[-2:])
            found = re.search(re.escape(before) + r" (\d+(?:\.\d+)*)", page)
            if not found:
                raise ValueError(f"cannot resolve {m[0]} in {pdf}")
            return " " + found[1]

        text = re.sub(r"~?\\ref\{[^}]+\}", ref, text)
    for command in ("emph", "textbf", "textit", "texttt", "large", "mbox"):
        text = re.sub(r"\\" + command + r"\{([^{}]*)\}", r"\1", text)
    text = re.sub(r"\\href\{[^}]*\}\{([^}]*)\}", r"\1", text)
    text = re.sub(r"\\([\"'`^~c])\{?([A-Za-z])\}?", lambda m: m[2] + ACCENTS[m[1]], text)
    parts = re.split(r"(\$[^$]+\$)", text)
    for i in range(0, len(parts), 2):  # prose only, never inside math
        parts[i] = parts[i].replace("---", "\u2014").replace("--", "\u2013").replace("~", " ")
        parts[i] = parts[i].replace("\\S ", "\u00a7").replace("\\S", "\u00a7").replace("\\ldots", "\u2026")
    return unicodedata.normalize("NFC", " ".join("".join(parts).split()))


def from_tex(tex_path, pdf):
    tex = tex_path.read_text(encoding="utf-8")
    title = arg(tex, "title")
    thanks = arg(title, "thanks") or ""
    title = title.replace("\\thanks{" + thanks + "}", "")
    # A subtitle is set as \\[4pt]{\large ...} after the bold title.
    sub = re.search(r"\\\\(?:\[[^\]]*\])?\s*\{\\large\s*(.*)\}\s*$", title, re.S)
    if sub:
        title = title[:sub.start()]
    title = re.sub(r"\\\\(\[[^\]]*\])?", " ", title)
    abstract = tex.split("\\begin{abstract}", 1)[1].split("\\end{abstract}", 1)[0]
    authors = [a.strip() for a in arg(tex, "author").split("\\and")]
    out = {
        "title": plain(title, tex, pdf),
        "abstract": plain(abstract, tex, pdf),
        "date": datetime.datetime.strptime(arg(tex, "date"), "%B %d, %Y").date().isoformat(),
        "authors": authors,
        "review": "unrefereed" if "not been peer reviewed" in thanks else None,
    }
    if sub:
        out["subtitle"] = plain(sub[1], tex, pdf)
    return out


def papers(project, order):
    """(folder, tex, pdf) for each paper in a project: catalog order, then supplements by folder."""
    found = []
    for tex in sorted((ROOT / project / "results").glob("**/paper/*.tex")):
        pdf = tex.with_name("paper.pdf" if tex.stem == "main" else tex.stem + ".pdf")
        if "\\begin{document}" in tex.read_text(encoding="utf-8") and pdf.exists():
            found.append((tex.parent.parent, tex, pdf))
    rank = {(ROOT / project / "results" / rid): i for i, rid in enumerate(order)}
    return sorted(found, key=lambda p: (p[1].stem != "main", rank.get(p[0], len(rank)), str(p[0])))


def main():
    commit = os.environ.get("GITHUB_SHA") or subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True, check=True
    ).stdout.strip()
    results, projects, taken = [], [], set()

    for project in PROJECTS:
        listed = {item["id"]: item for item in
                  json.loads((ROOT / project / "catalog.json").read_text(encoding="utf-8"))["results"]}
        title = (ROOT / project / "README.md").read_text(encoding="utf-8").splitlines()[0].lstrip("# ")
        projects.append({"id": project, "title": title, "url": f"{REPO}/tree/{commit}/{project}"})
        ids = {}  # folder and stem -> site id, to link a supplement to its parent

        for folder, tex, pdf in papers(project, list(listed)):
            rel = folder.relative_to(ROOT / project / "results")
            rid = "-".join(rel.parts) + ("" if tex.stem == "main" else f"-{tex.stem}")
            if rid in taken:
                rid = f"{project}-{rid}"
            taken.add(rid)
            ids[(folder, tex.stem)] = rid

            item = {RENAME.get(project, {}).get(k, k): v for k, v in
                    listed.get(str(rel), {}).items()} if tex.stem == "main" else {}
            entry = {k: v for k, v in from_tex(tex, pdf).items() if v is not None}
            entry.update({k: v for k, v in item.items() if k in FIELDS and k != "id"})
            entry["id"], entry["project"] = rid, project
            entry["paper"] = upload(rid, pdf, "application/pdf")
            if "figure" in item:
                entry["figure"] = upload(rid, folder / item["figure"], "image/svg+xml")
            entry["source"] = str(tex.relative_to(folder))
            if "review_notes" not in entry and (folder / "REVIEW.md").exists():
                entry["review_notes"] = "REVIEW.md"
            for parent in [folder, *folder.parents]:
                if (parent, "main") in ids and (parent, "main") != (folder, tex.stem):
                    entry["parent"] = ids[(parent, "main")]
                    break

            # Source files link to this exact commit, so a link never points at a later edit.
            base = f"{REPO}/blob/{commit}/{project}/results/{rel}"
            for field in LINKS:
                if field in entry:
                    entry[field] = f"{base}/{entry[field]}"
            if "examples" in entry:
                entry["examples"] = [f"{base}/{e}" for e in entry["examples"]]
            entry["folder"] = f"{REPO}/tree/{commit}/{project}/results/{rel}"
            results.append({k: entry[k] for k in FIELDS if k in entry})

    site = {
        "repo": REPO,
        "commit": commit,
        "published": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "projects": projects,
        "results": results,
    }

    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "catalog.json"
        path.write_text(json.dumps(site, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        # Short cache: the site build reads it right after this upload.
        put("math/catalog.json", path, "application/json", "public, max-age=60")
        if DRY:
            print(path.read_text(encoding="utf-8"))

    hook = os.environ.get("SITE_DEPLOY_HOOK")
    if hook and not DRY:
        with urllib.request.urlopen(urllib.request.Request(hook, method="POST")) as r:
            print(f"deploy hook: {r.status}", file=sys.stderr)

    # Tell search engines the pages changed. They crawl on their own schedule, after the deploy.
    urls = [f"{SITE}/math", f"{SITE}/llms.txt"] + [
        f"{SITE}/math/{r['id']}{ext}" for r in results for ext in ("", ".md")
    ]
    if not DRY:
        body = json.dumps({"host": "shishirpai.com", "key": INDEXNOW_KEY,
                           "keyLocation": f"{SITE}/{INDEXNOW_KEY}.txt", "urlList": urls})
        req = urllib.request.Request("https://api.indexnow.org/indexnow", data=body.encode(),
                                     headers={"content-type": "application/json"}, method="POST")
        try:
            with urllib.request.urlopen(req) as r:
                print(f"indexnow: {r.status}", file=sys.stderr)
        except urllib.error.HTTPError as e:
            # Not fatal: the pages are live either way, and the sitemap still lists them.
            print(f"indexnow: {e.code}", file=sys.stderr)


if __name__ == "__main__":
    main()
