"""Local, machine-readable reproduction of the checks in this snapshot."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import hashlib
import json
import argparse
import re
import sys

ROOT = Path(__file__).resolve().parent
CAT = json.loads((ROOT/"catalog.json").read_text())["results"]


def require(test, message):
    if not test:
        raise RuntimeError(message)


def run(path, *cmd):
    proc = subprocess.run(cmd, cwd=path, capture_output=True, text=True)
    require(not proc.returncode, str(cmd)+" failed\n"+(proc.stdout+proc.stderr)[-2500:])
    return proc.stdout


def check_lean(d, row):
    base = d/"lean"
    require((base/"lean-toolchain").read_text().strip()==row["toolchain"],"Lean pin differs")
    packages = json.loads((base/"lake-manifest.json").read_text())["packages"]
    require(any(p["name"]=="mathlib" and p["rev"]==row["mathlib"] for p in packages),"Mathlib pin differs")
    for file in base.glob("*.lean"):
        require(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|opaque|csimp|ofReduceBool|trustCompiler)\b",file.read_text()),str(file)+" requires review")
    version = run(base,"lake","env","lean","--version").strip()
    require("version 4.36.0," in version,"unexpected Lean version")
    run(base,"lake","build")
    report = run(base,"lake","env","lean","Audit.lean")
    audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",report)
    audits += [(name,"") for name in re.findall(r"'([^']+)' does not depend on any axioms",report)]
    expected = row["audit_names"]
    require(sorted(name for name,_ in audits)==sorted(expected),"unexpected axiom report list")
    require(any(name==row["theorem"] for name,_ in audits),"missing advertised theorem")
    for name,axioms in audits:
        allowed = {"propext","Classical.choice","Quot.sound"}
        expected_axioms = set(row.get("reduced_axioms",{}).get(name,allowed))
        require(set(axioms.split(", ") if axioms else [])==expected_axioms<=allowed,name+" axiom set changed")
    return {"version":version,"audits":{n:v or "none" for n,v in audits},"scope":row["formalized"]}


def paper(d):
    base = d/"paper"
    with TemporaryDirectory() as tmp:
        for _ in range(2):
            report = run(base,"pdflatex","-halt-on-error","-interaction=nonstopmode",
                         "-jobname=paper","-output-directory="+tmp,"main.tex")
        require("Overfull" not in report and "undefined references" not in report,"inspect typesetting")
        new = Path(tmp)/"paper.pdf"
        old = base/"paper.pdf"
        require(run(base,"pdftotext","-layout",str(new),"-")==run(base,"pdftotext","-layout",str(old),"-"),
                "PDF text differs from the rebuild")
        return {"matching_extracted_text":True,
                "bundled_sha256":hashlib.sha256(old.read_bytes()).hexdigest()}


def main():
    options = argparse.ArgumentParser()
    options.add_argument("mode",choices=["all","checks","paper","lean"])
    options.add_argument("--result",choices=[r["id"] for r in CAT])
    a = options.parse_args()
    out = dict(ok=False,mode=a.mode,results={})
    try:
        for row in CAT:
            if a.result and row["id"]!=a.result:
                continue
            d = ROOT/"results"/row["id"]
            cur = out["results"][row["id"]] = {}
            if a.mode in ("checks","all"):
                cur["checks"] = []
                for py in row["examples"]:
                    result = json.loads(run(d,sys.executable,"-B",py))
                    require(result==json.loads((d/py).with_suffix(".json").read_text()),"check differs "+py)
                    cur["checks"].append(py)
            if a.mode in ("paper","all"):
                cur["paper"] = paper(d)
            if a.mode in ("lean","all"):
                cur["lean"] = check_lean(d,row)
        if not a.result and a.mode in ("checks","all"):
            tests = json.loads(run(ROOT,sys.executable,"-B","test_spectrum.py"))
            require(tests==json.loads((ROOT/"test_spectrum.json").read_text()),"query regression differs")
            out["spectrum_interface"] = tests
        out["ok"] = True
    except Exception as exc:
        out["error"] = str(exc)
    print(json.dumps(out,indent=2))
    return 0 if out["ok"] else 1


if __name__=="__main__":
    sys.exit(main())
