#!/usr/bin/env bash
# Run after lake build in the parent disk project's lean directory.
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for name in audit; do
  python3 -B "checks/$name.py" | tee "$d/$name.json"
  diff -u "checks/$name.json" "$d/$name.json"
done
"${CXX:-g++}" -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all checks/transfer.cpp -o "$d/test"
for mode in 0 1; do
  "$d/test" "$mode" < checks/prices.txt
done | tee "$d/counts"
diff -u checks/counts.txt "$d/counts"
if [[ ${1:-} == --alternate ]]; then
  python3 -B checks/alternate.py | tee "$d/python"
  diff -u checks/alternate.txt "$d/python"
fi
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
  lake env lean ../critical/lean/Endpoint.lean | tee "$d/lean"
)
python3 -B - "$d/lean" <<'PY'
from pathlib import Path
import re, sys
src = Path('lean/Endpoint.lean').read_text()
if re.search(r'\b(sorry|admit|axiom|native_decide)\b', src):
    raise SystemExit('Check source')
names = "constants propagate fan_count marked_pair marked_star sum_faces cancel exceeds short endpoint cut_cost exact_at_endpoint below".split()
if re.findall(r'^theorem (\w+)',src,flags=re.M) != names:
    raise SystemExit("Public theorem list changed")
want = [f"'GroemerDisks.Endpoint.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
for i,n in enumerate(names):
    if n=="fan_count":
        want[i] = want[i].replace("Classical.choice, ", "")
if Path(sys.argv[1]).read_text().splitlines() != want:
    raise SystemExit("Inspect the Lean audit")
print("Passed both interval trees, table and analytic checks, controls, PDF text comparison and",len(names),"Lean audits")
PY
