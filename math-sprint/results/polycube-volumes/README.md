# Three small gaps in the volume spectrum of polycubes

[Paper](paper/paper.pdf) · [LaTeX source](paper/main.tex) · [Review notes](REVIEW.md) · [Lean](lean/PolycubeVolumes.lean) · [Audit](lean/Audit.lean)

The source questions are Conjectures 1 and 2 on p. 66 of [Kurz, arXiv:2612.18485v1](https://arxiv.org/abs/2612.18485v1). Here m = 6(vol(conv P) − n).

| Value | Range | Claimed exact condition, with each factor at least two |
| --- | --- | --- |
| 10 | n ≥ 5 | n + 2 = abc |
| 11 | n ≥ 7 | n + 2 = abc, or n + 3 = 2vw, or n ≡ 2 mod 6 |
| 13 | n ≥ 7 | 4 divides n, or n ≡ 1 mod 6 |

For 10 the shape is always a box with two cells removed. For 13 the argument also forces a bounding dimension of two. Kurz supplied the existence constructions. The manuscript's contribution is necessity.

The Lean theorem `PolycubeVolumes.projection_bound` bounds the number of incomplete layers by a sum of two counts of missing triples. Its corollary `at_most_two` is the combinatorial step of Lemma 3 under explicit bounds on these counts. The classification and analytic estimates remain manuscript proofs.

From the snapshot root run `python3 -B verify.py all --result polycube-volumes`. From this directory the two finite tests can be run directly with `python3 -B checks/slabs.py` and `python3 -B checks/cube.py`.
