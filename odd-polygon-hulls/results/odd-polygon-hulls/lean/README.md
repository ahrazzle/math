# Convex hulls of regular odd polygons in Lean 4

The main theorem is `OddHulls.asymptotic` in [OddHulls.lean](OddHulls.lean). The source question is Sascha Kurz, [Polyominoes with maximum convex hull](https://arxiv.org/abs/2612.18485v1), Part II §II.9, p. 112 and §II.11 problem 3.

For every fixed odd integer $k\ge 5$, the supremum $M_k(n)$ of normalized convex hull areas satisfies

$$
M_k(n) = \alpha_k n^2 + O_k(n),\qquad
\alpha_k=\frac{\cos^2(\pi/(2k))\cot(\pi/k)\cot(\pi/(2k))}{k^2}.
$$

The statement uses Mathlib's `Asymptotics.IsBigO` at `Filter.atTop`. The only hypotheses are `5 ≤ k` and `Odd k`. Both area bounds are proved in the project. The lower construction follows Kurz's zigzag idea with an odd number of midpoint steps in each run.

## Reproduce the check

Install [elan](https://github.com/leanprover/elan) and Git, then run the following from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
for f in OddHulls/*.lean; do LEAN_NUM_THREADS=1 lake env leanchecker --verbose "OddHulls.$(basename "$f" .lean)" || break; done
LEAN_NUM_THREADS=1 lake env lean Extras/ReplayRoot.lean
```

Lean and Mathlib are pinned to v4.36.0. Keep `lake-manifest.json` to reproduce the dependency versions. The first build downloads the toolchain, libraries and compiled Mathlib cache. Allow several gigabytes of disk space.

[Audit.lean](Audit.lean) restates the result with the area, supremum, admissibility conditions and coefficient expanded. It applies the main theorem directly, then prints its axioms. Expect only `propext`, `Classical.choice`, and `Quot.sound`. The last command replays the local declarations against their imports using Lean's kernel.

## Mathematical model

The plane is $\mathbb R\times\mathbb R$ with its usual Lebesgue measure. Coordinates are chosen so that the apothem is $1/2$. The area unit is defined by the elementary regular polygon formula $A_k=k\tan(\pi/k)/4$.

* A tile is represented by the midpoint of a distinguished side and an integer normal direction $t$ measured in units of $\pi/k$. Its center is half a unit inward. Its polygon is the actual convex hull of the $k$ points at radius $1/(2\cos(\pi/k))$ and angles $(t+2r+1)\pi/k$ from the center.
* `Assembly` starts with two tiles sharing a side. Each attachment identifies the new tile's anchor with a selected side midpoint and reverses its normal. This describes an ordering along a spanning tree of contacts. Additional contacts are allowed. Take the first shared side as the reference for orientation.
* `Legal` requires exactly $n$ distinct tiles and pairwise disjoint interiors. `M` uses the supremum of the ratios of the Lebesgue areas of the hulls of the unions to $A_k$. For $n<2$ the class is empty and the formal convention is $M=0$. This has no effect on the asymptotic statement.

The proof uses these coordinates and this inductive definition of edge-connectedness directly. It does not separately identify them with a second definition via arbitrary rigid motions and an abstract contact graph, or derive the regular polygon area formula from Lebesgue measure. The theorem concerns the leading term. The optional structural observations in §5 of the accompanying informal note are outside this formalization.

## Guide to the proofs

| File under OddHulls/ | Content |
| --- | --- |
| Kernel | Sharp quadratic bound for the matrix of absolute sines. Averaging projections reduces the zero-sum inequality to real-line distances. |
| Slicing, Transport | Planar area estimates for extending a convex hull by a point or a segment. |
| Tree | Induction over a tree of midpoint displacements controls every directional width and the area simultaneously. |
| Pad | Two segment additions enclose the full cells in a square enlargement of the midpoint hull. |
| Cells | Oddness bounds the length of each chord by $\cos(\pi/(2k))$. The anchors of the initial pair coincide. Each further attachment adds one chord. |
| Result | The supremum, admissibility, normalization and finite upper estimate. |
| Fan | Area lower bound for a polygonal arc by adding triangles whose intersections have measure zero. |
| Support, Chain | Supporting lines of cells and separation of nonconsecutive cells by projection. |
| Zigzag | Explicit paths of legal tiles and the equally spaced corner points inside their hulls. |

The finite estimates for $n\ge 2k+2$ are

$$
\alpha_k(n-2k-2)^2\le M_k(n)\le\alpha_k n^2 + 16n/A_k.
$$

The constants in the linear error differ from the informal proof. A square enclosure simplifies the upper estimate, and extending the final run handles arbitrary sizes in the lower estimate. The leading term is unchanged.

## Attribution

The planar growth lemmas in Slicing and Transport, the determinant definition and the parallelogram calculation at the beginning of Fan are adapted from Pragyaan Gaur's [Polyhex-Hull](https://github.com/pragyaangaur/Polyhex-Hull/tree/d3fa0287ad18bf435e3b16b779e16cedeca21476), with the MIT notice in [OddHulls/LICENSE-Gaur](OddHulls/LICENSE-Gaur). See also [The maximum area of the convex hull of a polyhex](https://arxiv.org/abs/2609.30310v2), Lemmas 6–7. No checkout of that repository is needed. The rest of this project was produced with the AI system Astra 6.3 for this formalization.

## Single-file version

[Extras/OddHullsStandalone.lean](Extras/OddHullsStandalone.lean) contains the same proofs and expanded audit in one file. It imports only Mathlib. To check it separately, use `lake env lean Extras/OddHullsStandalone.lean`. Use this as an alternative to importing the project modules, as it declares the same names.

Regenerate this export with `python3 standalone.py` from this directory. Check for drift with `python3 standalone.py --check`.

[Full verification instructions](../../../VERIFY.md) · [Verification records](../verification/) · [Mathematical scope](../REVIEW.md)
