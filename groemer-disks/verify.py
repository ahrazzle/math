"""Verifier for the enclosed disk result. The proof boundary is in REVIEW.md."""
import argparse
from pathlib import Path
import hashlib, json, re, subprocess, sys, tempfile

root = Path(__file__).resolve().parent
base = root/"results"/"groemer-disks"
lean = base/"lean"
record = {"ok":False,"result":"groemer-disks"}
allowed = {"propext","Classical.choice","Quot.sound"}
pin = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"


def check(cond, msg):
    if not cond:
        raise ValueError(msg)


def run(*args, cwd=lean):
    p = subprocess.run(args,cwd=cwd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(" ".join(args)+"\n"+p.stdout[-1800:])
    return p.stdout


def audit(text,src="Audit.lean",count=510):
    lines = [s.strip() for s in text.splitlines() if s.startswith("'")]
    names = re.findall(r"^#print axioms (\S+)",(lean/src).read_text(),re.M)
    check(len(names)==len(set(names))==count and len(lines)==len(names),"Audit entry count changed")
    check(not re.search(r"(?:error|warning)(?:\(.*\))?:|sorryAx",text),"Lean diagnostics")
    for main in ("disk_inequality","geometric_rigidity","through_million","minimum_121","sharp_of_dickson"):
        check("GroemerDisks.Plane.Net."+main in names,"Missing audit "+main)
    used = set()
    for s,n in zip(lines,names):
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",s)
        check(m and m[1]==n,"Unexpected axiom report "+s)
        if m[2]:
            used.update(m[2].split(", "))
    check(used<=allowed,"Unexpected axiom set "+str(used))
    return {"declarations":len(names),"axioms":sorted(used)}


def sources():
    run(sys.executable,"-B","standalone.py","--check")
    deps = json.loads((lean/"lake-manifest.json").read_text())["packages"]
    check([d["rev"] for d in deps if d["name"]=="mathlib"]==[pin],"Mathlib pin mismatch")
    check((lean/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.36.0","Lean pin mismatch")
    fs = list((lean/"GroemerDisks").glob("*.lean"))
    modules = {"GroemerDisks."+p.stem for p in fs}|{"GroemerDisks"}
    check(len(modules)==85,"Unexpected module set")
    run(sys.executable,"-B","checks/generate.py","--check",cwd=base)
    log = (base/"verification"/"replay.log").read_text().splitlines()
    check(sorted(log)==sorted("replaying "+m for m in modules),"Recorded replay coverage mismatch")
    record["archived_audit"] = audit((base/"verification"/"audit.log").read_text())
    record["archived_standalone"]=audit((base/"verification"/"standalone.log").read_text(),
                                          "Extras/GroemerDisksStandalone.lean",38)
    record["modules_in_archived_replay"] = len(log)
    manifest = root/"SHA256SUMS"
    if manifest.is_file():
        rows = manifest.read_text().splitlines()
        for row in rows:
            sha, path = row.split("  ",1)
            check(hashlib.sha256((root/path).read_bytes()).hexdigest()==sha,"Checksum mismatch "+path)
        record["checksums"]=len(rows)


def examples():
    test = json.loads(run(sys.executable,"-B","checks/test.py",cwd=base))
    check(test==json.loads((base/"verification"/"numerics.json").read_text()),"Example output changed")
    record["integer_check"] = test


def formal():
    build=run("lake","build")
    check("declaration uses" not in build and "sorry" not in build,"Build reported a hole")
    version = run("lake","env","lean","--version")
    check("version 4.36.0," in version,"Unexpected Lean version")
    check(run("git","-C",".lake/packages/mathlib","rev-parse","HEAD").strip()==pin,"Unexpected Mathlib checkout")
    record["lean"]=version.strip()
    record["live_audit"]=audit(run("lake","env","lean","Audit.lean"))


def paper():
    with tempfile.TemporaryDirectory() as tmp:
        for _ in range(2):
            t = run("pdflatex","-halt-on-error","-interaction=nonstopmode","-jobname=paper",
                    "-output-directory="+tmp,"main.tex",cwd=base/"paper")
        check("Overfull" not in t and "8 pages" in t,"Inspect typesetting")
        def pdf(p):
            return run("pdftotext",str(p),"-",cwd=tmp).split()
        check(pdf(Path(tmp)/"paper.pdf")==pdf(base/"paper"/"paper.pdf"),"Compiled text differs")
    record["paper_pages"]=8


if __name__=="__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("mode",choices=["all","source","lean","paper","examples"],nargs="?",default="all")
    ap.add_argument("--result",choices=["groemer-disks"],default="groemer-disks")
    ap.add_argument("--replay",action="store_true")
    ap.add_argument("--standalone",action="store_true")
    a=ap.parse_args()
    record.update(mode=a.mode,live_replay=False,live_standalone=False)
    try:
        sources()
        if a.mode in ("all","examples"):
            examples()
        if a.mode in ("all","paper"):
            paper()
        if a.mode in ("all","lean") or a.replay or a.standalone:
            formal()
        if a.replay:
            r=run("bash","replay.sh")
            check(sorted(s for s in r.splitlines() if s.startswith("replaying "))==
                  sorted((base/"verification"/"replay.log").read_text().splitlines()),"Replay coverage mismatch")
            record["live_replay"]=True
        if a.standalone:
            out=run("lake","env","lean","-DautoImplicit=false","Extras/GroemerDisksStandalone.lean")
            record["standalone_audit"]=audit(out,"Extras/GroemerDisksStandalone.lean",38)
            record["live_standalone"]=True
        record["ok"]=True
    except Exception as exc:
        record["error"]=str(exc)
    print(json.dumps(record,indent=2))
    sys.exit(0 if record["ok"] else 1)

