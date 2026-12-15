# A prime obstruction in the convex hull spectrum of polycubes

[Paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/MissingVolume.lean) · [Audit](lean/Audit.lean) · [Review guide](REVIEW.md)

Let P be a face-connected union of n axis-parallel unit lattice cubes. Write m for six times the difference between the convex hull volume and n.

**Claim in the manuscript.** For every n ≥ 12, the value m = 16 is missing exactly when (n+3)/2, (n+5)/4 and (n+4)/3 are all prime integers.

At n = 119 the primes are 61, 31, 41. The proposed gap is hull volume 365/3. This contradicts the first assertion of Conjecture 3 under “Conjectures for d = 3” in [Kurz, arXiv:2612.18485v1, Part II, §II.6, p. 66](https://arxiv.org/pdf/2612.18485v1). Its second assertion about values near the maximum is separate.

The paper contains the full argument in ordinary mathematics. It is an AI-generated research draft awaiting independent review. Novelty is unconfirmed. The formal proofs cover the discrete width estimates, arithmetic criteria and several case reductions. They do not model convex hull volume in three dimensions.

## Generate and check examples

From this directory run

```sh
python3 -B checks/examples.py 118
python3 -B checks/examples.py 119
python3 -B checks/examples.py
```

A positive instance returns the lower corners of all n cells, after testing face connectivity and exact sixfold volume using the hull of actual cube vertices. A predicted gap returns the three primes and points back to the paper. The program makes no attempt to enumerate every polycube. With no argument it runs the regression suite. The expected output is in [examples.json](checks/examples.json).

## Verify the formal work and rebuild

From the snapshot root, with the tools listed in the root README, run

```sh
(cd results/missing-119/lean && lake exe cache get)
python3 -B verify.py all --result missing-119
```

Require exit code zero, mode `all` and JSON field `ok` equal to true. For a direct Lean check use `lake build && lake env lean Audit.lean` from the Lean directory. The project uses Lean 4.36.0 and the collection's pinned Mathlib revision. Read the audit statements before interpreting the result.
