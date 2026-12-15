# The small convex hull spectrum of polycubes

[Paper](paper/paper.pdf) · [Source](paper/main.tex) · [Lean computation](lean/Scalar69.lean) · [Lemmas](lean/SmallSpectrum.lean) · [Audit](lean/Audit.lean) · [Review](REVIEW.md)

For a face-connected union of n unit lattice cubes, let m equal six times its convex hull volume minus 6n. The manuscript gives necessary and sufficient conditions for every m from 0 through 19 when n ≥ 12. Section 8 combines this result with [the upper range](../from-twenty/paper/paper.pdf) to give a candidate answer to [Kurz, Part II, §II.11, problem 7](https://arxiv.org/pdf/2612.18485v1) in dimension three.

**A concrete prediction is that 69 cubes cannot have hull volume 433/6.** This is m = 19, a value predicted to occur by the first clause of Conjecture 3 on p. 66. Section 9 (pages 11–14) gives a focused proof using the geometric estimates of Sections 3 and 4 (pages 3–6). The same value occurs for every n from 12 through 68 and again at 70. The other unexpected gaps begin at n = 82 for m = 17 and at n = 119 for m = 16.

This AI-generated proof awaits independent review. Priority is unconfirmed. Lean checks the finite scalar calculation for the counterexample and several discrete steps. Translating the geometry to the scalar data requires reading the paper.

## Quick checks

```sh
python3 -B checks/witnesses.py 69 19
python3 -B checks/witnesses.py 70 19
(cd lean && lake exe cache get && lake build && lake env lean Audit.lean)
```

The first command applies the arithmetic rule. The second supplies 70 lower corners, checks face connectivity and computes the exact volume. To check the finite obstruction in isolation using the pinned Lean distribution, run `cd lean && lean Scalar69.lean`. This file imports only the standard library.

From the snapshot root, run `python3 -B verify.py all --result small-spectrum`. Require exit code zero, JSON field `ok` true and mode `all`. A C++17 compiler named `g++` is needed for the small census. Other check programs use only the Python standard library. Keep assertions enabled. See the [review guide](REVIEW.md) for the connection between tests and claims.
