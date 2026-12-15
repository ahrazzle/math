# Every polycube excess from twenty to the maximum

[Paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/FromTwenty.lean) · [Audit](lean/Audit.lean) · [Finite proof](checks/finite.py) · [Review guide](REVIEW.md)

**Claim in the manuscript.** For every n ≥ 12, all integers from 20 through the maximum M(n) occur as six times the volume added by taking the convex hull of a face-connected union of n unit lattice cubes.

The motivation is Conjecture 3 in [Kurz, arXiv:2612.18485v1, §II.6, p. 66](https://arxiv.org/pdf/2612.18485v1). The [prime obstruction](../missing-119/README.md) addresses a gap below this interval. The present proof leaves 17 and 19 undecided. It improves the range obtained in the [earlier note](../upper-spectrum/README.md) for n ≥ 12. That note retains a result for 9 ≤ n ≤ 11 and a different proof for large n.

The proof uses a new construction at each increase in maximum volume. Extra cells can then fill part of the same hull. For small excesses a pair of caps on a four-column box suffices, with a separate planar construction for 21.

## Verification

The result is an unrefereed AI-generated draft. Its proof requires both the mathematical argument and an exact finite calculation. The Lean files cover a subset of the arithmetic. Priority is unconfirmed.

From this directory run

```sh
python3 -B checks/finite.py
python3 -B checks/crosscheck.py
(cd lean && lake exe cache get && lake build && lake env lean Audit.lean)
```

From the root of this snapshot run

```sh
python3 -B verify.py all --result from-twenty
```

Require exit status zero and JSON fields `ok` true and `mode` equal to `all`. The geometry and the interpretation of the finite certificate require human review. The finite proof uses Python 3.9+ and only its standard library. The exact pins are in the standalone Lake project.

## Inspect a witness

Each row of [witnesses.json](checks/witnesses.json) is a triple consisting of n, m and the n integer lower corners. The file covers the 870 targets remaining after the finite construction test. It is an input to the proof. For example, run the following command to display the shape realizing m = 158 with 14 cells.

```sh
python3 -c 'import json; print(next(p for n,m,p in json.load(open("checks/witnesses.json")) if (n,m)==(14,158)))'
```
