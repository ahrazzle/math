# Connected systems of d+2 segments

[Paper](paper/paper.pdf) · [Source](paper/main.tex) · [Lean](lean/GoriTwo.lean) · [Audit](lean/Audit.lean) · [Review](REVIEW.md)

Given positive segment lengths, maximize the volume of the convex hull of their connected union. [Gori's Conjecture 1.9](https://doi.org/10.68381/jca14005) predicts an optimizer supported on an injective nonnegative convex polygonal curve. [Kurz, Part II, §II.4](https://arxiv.org/abs/2612.18485v1) lists the remaining cases starting at d ≥ 3 and n ≥ d+2.

Section 1 (page 1) gives a candidate proof for **n = d+2, every d ≥ 2 and arbitrary prescribed positive lengths** (d = 2 recovers Siegel's result, Gori Theorem 1.6). The two-dimensional kernel supplies the ordering required by Gori's Theorem 1.5. Sections 2 and 3 (pages 2 and 3) give a sharp variational formula and matching frame construction. With five unit segments in three dimensions the proposed maximum is (5/3)^(3/2) cot(π/10) / 6.

This AI-generated draft awaits review. Priority is unverified. It leaves the cases d ≥ 3 and n ≥ d+3 unresolved. The Lean file verifies two algebraic implications, with the geometric and spectral arguments on paper.

## Verify

Run from this directory with Python 3.9+, elan, Git and the typesetting tools in the root README.

```sh
python3 -B checks/frames.py
(cd lean && lake exe cache get && lake build && lake env lean Audit.lean)
(cd ../.. && python3 -B verify.py all --result gori-two)
```

Require a zero exit code and final JSON with mode `all` and `ok` true. Check [the review guide](REVIEW.md) before interpreting the scope.
