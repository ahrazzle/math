#!/usr/bin/env bash
# Run after lake build in the parent disk project's lean directory.
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for name in bounds bridge controls; do
  python3 -B "checks/$name.py" | tee "$d/$name.json"
  diff -u "checks/$name.json" "$d/$name.json"
done
(
  cd paper
  for pass in 1 2; do
    pdflatex -interaction=nonstopmode -halt-on-error -jobname=paper -output-directory="$d" main.tex > "$d/log"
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
  lake env lean ../outer/lean/Outer.lean | tee "$d/lean"
)
python3 -B - "$d/lean" <<'PY'
from pathlib import Path
import re, sys
src = Path('lean/Outer.lean').read_text()
if re.search(r'\b(sorry|admit|axiom|native_decide)\b', src):
    raise SystemExit('Check source')
names = "narrow merge no_spare budget forbidden_bonus paired double_fan single_fan restored_tip low_endpoint high_endpoint short_price middle_price restored_surplus step telescope obstruction double_chord prefix_cost stretched count_edges".split()
if re.findall(r'^theorem (\w+)',src,flags=re.M) != names:
    raise SystemExit("Public theorem list changed")
want = [f"'GroemerDisks.Outer.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
if Path(sys.argv[1]).read_text().splitlines() != want:
    raise SystemExit("Inspect the Lean audit")
print("Passed both interval covers, two negative controls, PDF text comparison and",len(names),"Lean audits")
PY
