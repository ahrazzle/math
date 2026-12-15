# The first irregular layer in a disk packing

[PDF](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/Defects.lean) · [Review guide](REVIEW.md) · [Audit log](verification.txt)

This is Supplement III to [Minimum hulls of equal disks](../paper/paper.pdf). Follow it with [Supplement IV](../critical/README.md), which uses the one-step exclusion proved here and addresses the remaining cases. The open-case statement at the end of this note describes the situation before Supplement IV.

## Mathematical scope

For n ≥ 2 centers in the plane at mutual distances at least two, let C be their convex hull and B the closed unit disk. Define L = ⌈√(12n−3)⌉−3. Let ε = 1 when (L+3)²+3−12n = 9ⁱ(3s+2) for integers i ≥ 1, s ≥ 0, and ε = 0 otherwise.

* Theorem 1 proposes the sharp minimum πρ² + 2√3(n−1) + (2ρ−√3)(L+ε) of area(C+ρB) for √3/2 < ρ ≤ √3/2 + 81/200. Equality requires precisely a Groemer packing with perimeter 2(L+ε).
* Theorem 2 treats exceptional sizes at R = (1+√3)/2. If a packing meets or beats this value and its trimmed boundary has b < L steps, then j = L−b ≥ 2, its retained surplus at radius one exceeds 1.001j + 0.429, and there are at least two positive units of interior degree deficit. The references and trim convention appear on pages 1–3.

## Reproduce

Run from this directory with Python 3, Bash, pdfLaTeX, pdftotext and Lean 4.36.0. Keep the parent manifest and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
(cd ../lean && lake exe cache get && lake build GroemerDisks)
bash ../outer/verify.sh
bash verify.sh
```

The last command compares both Python outputs, rebuilds the paper twice, compares PDF text and audits all 12 public declarations. See the [verification log](verification.txt). The research draft and the arithmetic formalization have different scopes. No independent review or priority is claimed.
