#!/usr/bin/env bash
# Run after lake build in lean/. This supplement is outside the snapshot catalog.
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 -B checks/radial.py | diff - checks/radial.json
(
  cd paper
  for pass in 1 2; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$tmp" radial.tex > "$tmp/texlog"
  done
  if grep -E 'Overfull|undefined references' "$tmp/texlog"; then exit 1; fi
  pdftotext -layout radial.pdf "$tmp/bundled.txt"
  pdftotext -layout "$tmp/radial.pdf" "$tmp/rebuilt.txt"
  diff "$tmp/bundled.txt" "$tmp/rebuilt.txt"
)
(
  cd lean
  lake env lean Extras/Radial.lean > "$tmp/lean"
  cat "$tmp/lean"
  python3 -B - "$tmp/lean" <<'PY'
import sys
from pathlib import Path
src=Path("Extras/Radial.lean").read_text()
for w in ("sorry","admit","axiom","native_decide"):
    if w in src.split():
        raise SystemExit(w)
names="bounds projected rising falling exposed chord_balance obstruction".split()
want=[f"'GroemerDisks.Radial.{k}' depends on axioms: [propext, Classical.choice, Quot.sound]" for k in names]
if Path(sys.argv[1]).read_text().splitlines()!=want:
    raise SystemExit("Inspect the supplement axiom audit")
print("Radial estimates, PDF text and seven Lean declarations checked")
PY
)
