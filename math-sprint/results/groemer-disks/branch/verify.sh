#!/usr/bin/env bash
# Run after lake build in the parent disk project's lean directory.
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 -B bundle.py --check
for name in audit local; do
  python3 -B "checks/$name.py" | tee "$d/$name.json"
  diff -u "checks/$name.json" "$d/$name.json"
done
"${CXX:-g++}" -O3 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all checks/transfer.cpp -o "$d/test"
for mode in 0 1; do
  "$d/test" "$mode" < ../critical/checks/prices.txt
done | tee "$d/counts"
diff -u checks/counts.txt "$d/counts"
if [[ ${1:-} == --alternate ]]; then
  pids=()
  for idx in 0 1 2; do
    python3 -B checks/alternate.py "$idx" > "$d/alt$idx" &
    pids+=("$!")
  done
  for pid in "${pids[@]}"; do wait "$pid"; done
  cat "$d"/alt[012] | tee "$d/python"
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
  lake env lean -R ../critical/lean -o "$d/Endpoint.olean" ../critical/lean/Endpoint.lean > "$d/previous"
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean ../branch/lean/Branch.lean' _ "$d" | tee "$d/lean"
)
python3 -B - "$d/lean" <<'PY'
from pathlib import Path
import re, sys
src = Path('lean/Branch.lean').read_text()
if re.search(r'\b(sorry|admit|axiom|native_decide)\b', src):
    raise SystemExit('Check source')
names = "rt3 numbers at_corner third half chord137 small large basic low_price high_price fee_pos growth fees_eq budget137 expensive equality Fan137.rigid prices over restoration split short_walk cut_price corner_price at_top at_R interval".split()
if re.findall(r'^theorem ([\w.]+)',src,flags=re.M) != names:
    raise SystemExit("Public theorem list changed")
want = [f"'GroemerDisks.Branch.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
if Path(sys.argv[1]).read_text().splitlines() != want:
    raise SystemExit("Inspect the Lean audit")
print("Passed local and transfer covers, table and analytic checks, controls, PDF text comparison and",len(names),"Lean audits")
PY

