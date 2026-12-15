"""Publish every result to shishirpai.com. Run by .github/workflows/publish.yml on a push to main.

Each PDF and figure goes to R2 under its content hash, so a published version never changes and
an old link keeps working. Then math/catalog.json, which the site reads at build time, gets the
new hashes, and the site's deploy hook starts a rebuild.

Needs CLOUDFLARE_API_TOKEN (R2 write on shishirpai-media), CLOUDFLARE_ACCOUNT_ID and
SITE_DEPLOY_HOOK in the environment. With --dry-run it prints the plan and uploads nothing.
"""
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parent.parent
# Only this project is published to the site.
PROJECT = "odd-polygon-hulls"
BUCKET = "shishirpai-media"
MEDIA = "https://media.shishirpai.com"
SITE = "https://shishirpai.com"
# IndexNow (Bing, Yandex, Seznam and the engines that read them). The key is public on purpose:
# the site serves it at /<key>.txt to prove it owns the host.
INDEXNOW_KEY = "7d37f1422ac3cff32ca1b2d6d2a0e9a9"
REPO = "https://github.com/mgpai22/math"
IMMUTABLE = "public, max-age=31536000, immutable"
DRY = "--dry-run" in sys.argv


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


def publish(item, commit):
    folder = ROOT / PROJECT / "results" / item["id"]
    out = dict(item)

    for field, kind in (("paper", "application/pdf"), ("figure", "image/svg+xml")):
        if field not in item:
            continue
        path = folder / item[field]
        data = path.read_bytes()
        digest = hashlib.sha256(data).hexdigest()
        key = f"math/{item['id']}/{digest[:16]}{path.suffix}"
        put(key, path, kind, IMMUTABLE)
        out[field] = {"url": f"{MEDIA}/{key}", "sha256": digest, "bytes": len(data)}

    # Source files link to this exact commit, so a link never points at a later edit.
    base = f"{REPO}/blob/{commit}/{PROJECT}/results/{item['id']}"
    for field in ("source", "lean", "audit", "review_notes", "examples"):
        if field in item:
            out[field] = f"{base}/{item[field]}"
    out["folder"] = f"{REPO}/tree/{commit}/{PROJECT}/results/{item['id']}"
    return out


def main():
    commit = os.environ.get("GITHUB_SHA") or subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True, check=True
    ).stdout.strip()
    catalog = json.loads((ROOT / PROJECT / "catalog.json").read_text(encoding="utf-8"))
    site = {
        "repo": REPO,
        "commit": commit,
        "published": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        "results": [publish(item, commit) for item in catalog["results"]],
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
        f"{SITE}/math/{r['id']}{ext}" for r in catalog["results"] for ext in ("", ".md")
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

