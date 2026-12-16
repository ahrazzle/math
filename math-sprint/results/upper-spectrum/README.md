# Filling the upper volume spectrum of polycubes

[Paper](paper/paper.pdf) · [LaTeX source](paper/main.tex) · [Review notes](REVIEW.md) · [Lean](lean/UpperSpectrum.lean) · [Audit](lean/Audit.lean)

The target is the top-range assertion and part of the general assertion of Conjecture 3 on p. 66 of [Kurz, arXiv:2612.18485v1](https://arxiv.org/abs/2612.18485v1). The draft gives explicit constructions at the top for every n ≥ 9, and covers the interval between Kurz's U(n) and M(n) for n ≥ 144. The rest of Conjecture 3 is outside this claim.

The program `python3 -B checks/trees.py 144 60000` returns a connected example with 144 cells and m = 60000 as JSON. Each point is a lower corner of a unit cube. The last two properties can be checked by counting the cells and computing six times the hull volume, here 60864. The program also accepts any other pair in the claimed intervals.

From the snapshot root run `python3 -B verify.py all --result upper-spectrum`. From this directory run `python3 -B checks/cover.py` for the finite part of the paper's proof or `python3 -B checks/trees.py` for example tests.

Lean proves the arithmetic of the second interval for every n ≥ 143 in `UpperSpectrum.upper_cover`, so neither the finite calculation nor the estimates for n ≥ 512 are assumed. Ahraz Arifuddin ([@ahrazzle](https://github.com/ahrazzle)) contributed this proof in [FiniteCover.lean](lean/UpperSpectrum/FiniteCover.lean). It uses only `Init` and no axioms. For an independent kernel replay run `lake env leanchecker --fresh UpperSpectrum.FiniteCover` in `lean`. Geometric realization remains on paper. See [REVIEW.md](REVIEW.md).
