# Two bounds for leaves of polyiamonds

[Paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Review guide](REVIEW.md) · [Lean](lean/PolyiamondLeaves.lean) · [Exact tests](checks/enumerate.json)

This short draft addresses the last two questions listed as open on [page 109 of Kurz, Part II, §II.8](https://arxiv.org/pdf/2612.18485v1). Both proofs are independent of the companion classification and its large finite search.

For any polyiamond with a spanning tree, let ν count its tree leaves and let D be the tree potential Ψ minus the area of the convex hull, measured in cells. The paper defines Ψ in its first display.

1. **Leaf inequality.** D ≥ ν − 6. A 13-cell tree with seven leaves and hull area 18 attains equality. See Figure 1 in Section 3.
2. **Apex inequality.** The slack in the apex lemma at any leaf is at most D if at most two leaves have that orientation and edge class. Consequently the apex lemma is sharp at every leaf when D = 0. This includes the case of a leaf with a branching parent and no leaf siblings. The eight-cell example in the source shows why a qualification is necessary when D is positive.

These are proposed paper proofs awaiting independent review. Lean checks the induction assuming the geometric estimates and the numerical part of the second proof.

## Reproduction

From this directory with Python 3.9+, Git, elan, TeX Live with TikZ and Poppler run

```sh
(cd lean && lake exe cache get)
(cd ../.. && python3 -B verify.py all --result polyiamond-leaves)
```

Require exit status zero, `ok` true and `mode` equal to `all`. For the individual checks use

```sh
python3 -B checks/enumerate.py
(cd lean && lake build && lake env lean Audit.lean)
```

The enumeration uses only the Python standard library. The numerical examples are tests, and the two arguments apply at every size. See the [review guide](REVIEW.md) for the geometric dependencies and the boundary of the Lean verification.
