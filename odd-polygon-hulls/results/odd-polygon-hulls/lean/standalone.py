"""Assemble the single-file proof from the modules. Run from lean/."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true", help="only check for drift")
args = parser.parse_args()

modules = ['Slicing', 'Transport', 'Kernel', 'Tree', 'Pad', 'Cells', 'Result', 'Support', 'Chain', 'Fan', 'Zigzag']
sources = [Path("OddHulls",m+".lean") for m in modules]+[Path('OddHulls.lean'),Path('Audit.lean')]
license_text = Path('OddHulls/LICENSE-Gaur').read_text(encoding="utf-8")
out = """import Mathlib

/-!
# Maximum hull area for odd regular polygons

Lean 4.36.0, Mathlib v4.36.0. See OddHulls.asymptotic and checked_statement at the end.
Source problem: Sascha Kurz, arXiv:2612.18485v1, §II.9.
The model fixes the apothem at 1/2, builds an assembly by full-side attachments,
and measures its convex hull by planar Lebesgue measure in units of k tan(π/k)/4.

The slicing and transport arguments, determinant definition and parallelogram lemmas
are adapted from Pragyaan Gaur's Polyhex-Hull (d3fa0287ad18bf435e3b16b779e16cedeca21476).
-/
/-
"""+license_text+"\n-/\n\nset_option autoImplicit false\n"
for p in sources:
    src = '\n'.join(line for line in p.read_text(encoding="utf-8").splitlines() if not line.startswith(('module','import ','public import ', '@[expose] public section')))
    out += '\n/- '+p.as_posix()+' -/\nsection\n'+src.strip()+'\n'+ ('end\n' if 'noncomputable section' in src else '')+'end\n'
target = Path("Extras/OddHullsStandalone.lean")
if args.check:
    if target.read_text(encoding="utf-8") != out:
        raise SystemExit("Standalone proof differs from the modules. Run python3 standalone.py in lean/.")
    print("Standalone source matches the modules.")
else:
    target.write_text(out, encoding="utf-8")
