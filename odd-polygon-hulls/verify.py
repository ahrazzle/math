"""Rebuild the research artifacts. JSON goes to stdout and progress to stderr."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {"OddHulls.maximum_upper", "OddHulls.maximum_lower",
            "OddHulls.legal_patch", "OddHulls.asymptotic", "checked_statement"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_axioms(output):
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    names = set()
    for name, raw in rows:
        values = set(raw.split(", "))
        require(values == ALLOWED, f"unexpected axioms for {name}: {raw}")
        names.add(name)
    require(REQUIRED <= names, f"missing audit rows: {sorted(REQUIRED - names)}")
    require("sorryAx" not in output, "unproved declaration found in audit")
    return sorted(names)


def run(args, report):
    data = json.loads((ROOT / "catalog.json").read_text(encoding="utf-8"))
    item = next(r for r in data["results"] if r["id"] == args.result)
    result = ROOT / "results" / item["id"]
    lean = result / "lean"
    log = ROOT / ".verification" / args.result
    log.mkdir(parents=True, exist_ok=True)

    def call(name, folder, *cmd, **env):
        print(f"[{name}] {' '.join(cmd)}", file=sys.stderr, flush=True)
        proc = subprocess.run(cmd, cwd=folder, env={**os.environ, **env},
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, encoding="utf-8", errors="replace")
        (log / (name + ".txt")).write_text(proc.stdout, encoding="utf-8")
        if proc.returncode:
            print(proc.stdout[-4000:], file=sys.stderr)
            raise RuntimeError(f"{name} failed with exit code {proc.returncode}")
        report["completed"].append(name)
        return proc.stdout

    pin = (lean / "lean-toolchain").read_text().strip()
    deps = json.loads((lean / "lake-manifest.json").read_text())["packages"]
    require(pin == item["toolchain"], "toolchain differs from catalog")
    require(any(p["name"] == "mathlib" and p["rev"] == item["mathlib"] for p in deps),
            "Mathlib differs from catalog")
    report.update(toolchain=pin, mathlib=item["mathlib"], theorem=item["theorem"])
    if args.mode in ("all", "lean"):
        if not args.cached:
            call("cache", lean, "lake", "exe", "cache", "get")
        call("build", lean, "lake", "build")
        audit = call("audit", lean, "lake", "env", "lean", "Audit.lean")
        report["checked"] = check_axioms(audit)
        report["axioms"] = sorted(ALLOWED)
        # leanchecker v4.36.0 crashes (exit 139) when one process replays two or
        # more modules, so each module gets its own process. A module name also
        # selects every module below it, so Extras/ReplayRoot.lean replays the
        # root alone with the same leanchecker routine.
        modules = sorted("OddHulls." + p.stem for p in (lean / "OddHulls").glob("*.lean"))
        actual = set()
        for module in modules:
            replay = call("replay-" + module, lean, "lake", "env", "leanchecker", "--verbose",
                          module, LEAN_NUM_THREADS="1")
            actual |= set(re.findall(r"^replaying (\S+)", replay, flags=re.M))
        replay = call("replay-OddHulls", lean, "lake", "env", "lean", "Extras/ReplayRoot.lean",
                      LEAN_NUM_THREADS="1")
        actual |= set(re.findall(r"^replaying (\S+)", replay, flags=re.M))
        expected = set(modules) | {"OddHulls"}
        require(expected <= actual, f"missing replay modules: {sorted(expected - actual)}")
        report["replayed_modules"] = len(expected)
        check_axioms(call("standalone", lean, "lake", "env", "lean",
                          "Extras/OddHullsStandalone.lean"))
    if args.mode in ("all", "paper"):
        paper = result / "paper"
        with tempfile.TemporaryDirectory() as tmp:
            for i in (1, 2):
                output = call(f"latex-{i}", paper, "pdflatex", "-halt-on-error",
                              "-interaction=nonstopmode", "-no-shell-escape",
                              f"-output-directory={tmp}", "main.tex")
            require("Overfull" not in output, "check LaTeX layout")
            pdf = Path(tmp) / "main.pdf"
            def text(name, path):
                return call(name, paper, "pdftotext", "-layout", str(path), "-").split()
            require(text("rebuilt", pdf) == text("published", paper / "paper.pdf"),
                    "extracted PDF text differs, inspect the two renderings")
            (log / "rebuilt.pdf").write_bytes(pdf.read_bytes())
            report["pdf_text_matches"] = True
    if args.mode in ("all", "examples"):
        out = call("examples", result, sys.executable, "checks/zigzag.py")
        require("All 671 constructions passed." in out, "unexpected example count")
        report["examples"] = 671


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["all", "lean", "paper", "examples"], default="all", nargs="?")
    parser.add_argument("--result", default="odd-polygon-hulls")
    parser.add_argument("--cached", action="store_true",
                        help="skip cache download if the pinned dependencies are already present")
    args = parser.parse_args()
    report = {"result": args.result, "mode": args.mode, "completed": [], "ok": False}
    try:
        run(args, report)
        report["ok"] = True
    except (OSError, ValueError, RuntimeError, KeyError, StopIteration) as e:
        report["error"] = str(e) or "unknown result or missing metadata"
    print(json.dumps(report, indent=2))
    sys.exit(0 if report["ok"] else 1)
