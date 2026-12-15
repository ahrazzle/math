# Maximizing the convex hull of six connected segments

[Paper](paper/paper.pdf) · [LaTeX source](paper/main.tex) · [Lean](lean/GoriSix.lean) · [Axiom audit](lean/Audit.lean) · [Review guide](REVIEW.md)

**Six unit segments in three dimensions have maximum convex hull volume 2, according to this draft.** The general result in the paper treats six arbitrary positive lengths. It proposes a solution to the case d = 3, n = 6 of [Gori's Conjecture 1.9](https://doi.org/10.68381/jca14005). A volume-maximizing arrangement is a convex polygonal path, even when the competitors can branch or meet at interior points. The six lengths can appear in any order on that path.

The key comparison is between the volume forms of all possible tree arrangements and the form for an ordered path. The proof uses an exact finite calculation, a normal form for a three-form in six dimensions and a polynomial inequality valid for every positive choice of weights.

This is an AI-generated, unrefereed candidate proof. Priority has not been established. The Lean part verifies the main scalar implication. The proof of the general conjecture remains open.

## Obtain coordinates

From this directory run

```sh
python3 -B checks/paths.py 1 1 1 1 1 1
python3 -B checks/paths.py 1 2 3 4 5 6
```

The output includes the numerical vertices, weights, measured volume and path bound. Section 9 gives exact unit steps. The program can also produce the comparison path for other numbers of lengths. The full connected-system comparison in this project is for six.

## Reproduce the proof checks

```sh
python3 -B checks/certificate.py
python3 -B checks/paths.py
(cd lean && lake exe cache get && lake build && lake env lean Audit.lean)
(cd ../.. && python3 -B verify.py all --result gori-six)
```

The Python scripts use the standard library and require assertions enabled. The first command exhausts the finite part of the proof. The second runs numerical tests. Require zero exit codes and a final verifier report with `ok` true and mode `all`. The exact scope is in [REVIEW.md](REVIEW.md).
