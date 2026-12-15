# A necessary boundary structure at the corner radius

[Paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/Outer.lean) · [Review and failure cases](REVIEW.md) · [Parent draft](../paper/paper.pdf)

This is a research supplement to the disk manuscript. It treats the exceptional sizes of Böröczky and Ruzsa at the parameter R = (1+√3)/2 in [Schürmann's Problem 1](https://doi.org/10.1007/s00454-002-0747-6). The full problem at R remains open in this work. No priority or independent validation is claimed.

## Proposed results

Take n noncollinear centers separated by at least two and let C be their convex hull. Define L = ⌈√(12n−3)⌉−3. Assume (L+3)²+3−12n = 9ⁱ(3s+2) for integers i ≥ 1 and s ≥ 0. Trim any Delaunay triangulation as in the paper, leaving b exterior steps. Suppose b < L and A(C)+R P(C) ≤ 2√3(n−1)+L+1.

* **Theorem 1** forces a chord-free simple outer cycle with six vertices incident to two triangles apiece and all others incident to three. Every deleted angle exceeds 142°. The interior is connected, its signed sum of degree deficits is zero, and 1 ≤ L−b ≤ 13.
* **Theorem 2** restricts every set of layers closed under taking ancestors. For example, take a path to the first layer with positive effective charge. If none of its layers has K < h, the path must contain a radial edge between two I triangles. If there is only one such edge it must exceed 2.046 in length. See pages 11–12 for the full inequality and definitions.

The second conclusion uses a cancellation across consecutive layers. The same function of the shared side length occurs in an upper and a lower price. A repeated demand on a radial edge contributes twice its price to the obstruction. A repeated supply offsets it.

## Verify from this directory

Use Python 3, Bash, diff, pdfLaTeX with the packages in the source, pdftotext, and the parent project's pinned Lean and Mathlib. With the parent already built, only the last command is needed.

```sh
(cd ../lean && lake exe cache get && lake build GroemerDisks)
bash verify.sh
```

The verifier compares three exact JSON outputs, rebuilds the PDF twice and compares extracted text, compiles the Lean supplement and checks all 21 public theorem audits. It is separate from the root catalog and from the first supplement's `radial.sh`. This project uses Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No new packages are required.

The full two theorems are computer-assisted paper arguments. The Lean file proves specific parts, including the trigonometric thresholds for the deletion profile, under the hypotheses stated in the source. The interval proofs use Python integer arithmetic. Read the [review guide](REVIEW.md) before integrating.
