#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for name in frames example sharp; do
  case "$name" in
    frames) python3 -B checks/frames.py > "$d/frames.json" ;;
    example) python3 -B checks/frames.py 120 10 > "$d/example.json" ;;
    sharp) python3 -B checks/sharp.py > "$d/sharp.json" ;;
  esac
  diff -u "checks/$name.json" "$d/$name.json"
  echo "Verified $name"
done
cat "$d/frames.json"
(
  cd paper
  for pass in 1 2; do
    pdflatex -halt-on-error -interaction=nonstopmode -jobname=paper -output-directory="$d" main.tex > "$d/log"
  done
  if grep -E 'Overfull|undefined references|undefined citations' "$d/log"; then exit 1; fi
  pdftotext -layout paper.pdf "$d/bundled.txt"
  pdftotext -layout "$d/paper.pdf" "$d/new.txt"
  diff -u "$d/bundled.txt" "$d/new.txt"
  echo 'PDF text matches the bundled copy'
)
(
 cd ../lean
 lake env lean --version
 lake env lean ../lattice/lean/Lattice.lean | tee "$d/loglean"
)
python3 -B - "$d/loglean" <<'PY'
import sys,re
from pathlib import Path
s=Path('lean/Lattice.lean').read_text()
names='roots constants tangent primitive edge range discard room sharp'.split()
if re.search(r'\b(sorry|admit|axiom|native_decide)\b',s) or re.findall(r'^theorem (\w+)',s,re.M)!=names:
    raise ValueError("Check source")
if Path(sys.argv[1]).read_text().splitlines()!=[f"'GroemerDisks.Lattice.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]:
    raise ValueError("Inspect the Lean audit")
print("Passed 9 Lean axiom audits")
PY
