# Counting polycubes of maximum convex hull volume

[Paper](paper/paper.pdf) · [Source](paper/main.tex) · [Lean](lean/PerfectPolycubes.lean) · [Review guide](REVIEW.md) · [Exact formulas](checks/formulas.json)

This research draft proposes an answer to [Kurz, §II.5 and §II.11 problem 1](https://arxiv.org/abs/2612.18485v1). It characterizes perfect polycubes and counts the maximizers for every dimension and number of cells. The theorem is a paper proof. Its central calculation about cross sections has been verified in Lean 4.36.0. Independent peer review and priority checks remain outstanding.

## Main results

* **Classification.** Label each whole-face adjacency by its coordinate axis. A polycube is tight if the sum of coordinate widths of the lower corners is one less than the cell count. For a tight polycube draw an arrow i → j whenever the edges parallel to i occur at different heights in direction j. Perfection is equivalent to the absence of a directed cycle. A tight polycube maximizes volume exactly when it is perfect and its widths differ by at most one.
* **Counting.** In any dimension d ≥ 2 and for n ≥ d+1, both counts are polynomial in n on each residue class modulo 2d, of degree 3d−3. The two conventions allow all lattice symmetries or only orientation-preserving ones. The proof reduces the problem to trees with at most 4d−3 edges. Formula (4) independently counts translation classes of specified widths.
* **Dimension three.** Just 149 reduced trees suffice. Section 11 gives the six binomial coefficient rows for free polycubes. For instance, at 13 cells there are 2,189 free maximizers and 4,185 up to rotations. At 12 cells the corresponding counts are 3,652 and 7,091.

## Use the counts

Run these commands in this directory. The first calculation directly evaluates the stored polynomial. The second regenerates it from trees at the requested cell count.

```sh
python3 -B count.py 3 13
python3 -B count.py 3 13 --rebuild
python3 -B count.py 4 1000000
python3 -B count.py 10 --leading
```

The count output includes maximum hull volume as an exact rational string. The leading coefficient command returns the integer L in Theorem 1. Tables for dimensions 2, 3 and 4 are bundled. Direct core generation becomes expensive above dimension four. The leading coefficient recurrence does not require generating the cores.

## Test your own polycube

Supply integer lower corners in JSON as an argument or on standard input. Axes in the output start at zero. The first example is the obstruction from page 55 of Kurz. The second is the counterexample to the old layer description on page 56.

```sh
python3 -B classify.py '[[0,1,0],[0,1,1],[1,0,1],[1,1,1],[1,1,2],[1,2,2],[2,0,1]]'
python3 -B classify.py '[[0,0,0],[0,0,1],[0,1,1],[0,2,1],[0,2,2],[1,2,2],[2,2,2],[2,2,3]]'
```

The program checks face connectivity, tightness and balance. For tight examples it returns a source order or a directed cycle. Its interpretation as a volume certificate uses Theorem 2.

## Reproduce

Use Python 3.9+ with assertions, Git, elan, TeX Live with TikZ and Poppler. The code uses only the Python standard library.

```sh
python3 -B checks/geometric.py
python3 -B checks/formulas.py
(cd lean && lake exe cache get && lake build && lake env lean Audit.lean)
(cd ../.. && python3 -B verify.py all --result perfect-polycubes)
```

Require exit code zero, mode `all` and `ok` true. Read [REVIEW.md](REVIEW.md) for the separation of geometric arguments, theorem checking and implementation checks. Nothing needs publishing or committing to run the verification.

