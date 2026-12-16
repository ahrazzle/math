# A direct correspondence between lattice hexagons and binary quadratic forms

[Paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Main Lean file](lean/HexagonForms.lean) · [Single-file proof](lean/Extras/HexagonFormsStandalone.lean) · [Review guide](REVIEW.md)

[Kurz, Part II, §II.11 problem 5](https://arxiv.org/pdf/2612.18485v1#page=123) asks for a bijective proof of an identity whose numerical value is already known. The draft proposes such a proof using integer minors and a Euclidean algorithm. It is awaiting independent review. No priority claim is made.

## Statement

For D positive, congruent to 0 or 3 modulo 4, with 9 not dividing D and D not congruent to 2 modulo 3, count integer triples satisfying

```text
3t² + 4(a² + ab + b²) = D,    a − b ≡ e mod 3,    e² ≡ D mod 3.
```

Choose a primitive triple of the same value and residue. Each proper class of positive integral binary quadratic forms of discriminant −D receives one orbit of triples under the six symmetries in §1. Its size is 12 divided by the order of the form’s proper automorphism group. In particular the number of triples on this residue is six times the Hurwitz class number H(D). The gcd of the three coordinates agrees with the gcd of the coefficients. The correspondence depends on the chosen primitive triple.

## Try it

Use Python 3.9 or newer with assertions enabled. No third-party packages are needed.

```sh
python3 -B hexagon.py decode 1 -1 3 --h 22
python3 -B hexagon.py encode 2 1 4 --h 22
python3 -B hexagon.py classes 31 --h 22
python3 -B hexagon.py classes 76 --side 1
```

The first command starts with the 38-cell example of Section 2 (Figure 1). Its minors are −1, 1, 1, −2, 0, −2. They give the form [5, −7, 4], properly equivalent to [2, 1, 4]. The inverse command returns six triples. For D = 31 the three distinct proper classes account for 18 triples on the chosen side. For D = 76 one of the four classes is imprimitive.

The argument `--h` is half the polyhex perimeter. With it, the output includes the corner cuts and six side lengths. At arbitrary h some sides may be negative. Check `feasible`. Without h, the program uses the residue D mod 3 by default when encoding. Use the same residue in both directions. The CLI handles exactly the discriminant range above.

## Verify

With Git, elan, TeX Live including TikZ, Poppler and Python installed, run from this directory

```sh
(cd lean && lake exe cache get)
(cd ../.. && python3 -B verify.py all --result hexagon-forms)
(cd lean && python3 -B standalone.py --check && lake env lean Extras/HexagonFormsStandalone.lean)
bash lean/replay.sh
```

Require exit status zero and JSON with `ok` true and `mode` equal to `all` from the second command. The last two commands are extra checks. For the exact Python census alone run `python3 -B checks/roundtrip.py`.

Lean verifies the correspondence, the primitive lift, the content refinement and the weighted identity given Dickson's diagonal representation. Lean also proves that the Gauss reduced forms are a complete system of proper representatives, so no class list is assumed. Shahid Arifuddin ([@ahrazzle](https://github.com/ahrazzle)) contributed this proof in [Reduced.lean](lean/HexagonForms/Reduced.lean). See [REVIEW.md](REVIEW.md). This project has 29 audited declarations. The code and geometric interpretation remain separate review tasks.
