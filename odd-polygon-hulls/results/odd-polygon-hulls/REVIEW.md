# Reviewing the mathematical claim

Read [Kurz, §II.9](https://arxiv.org/abs/2612.18485v1) beside the [note](paper/paper.pdf) and [expanded Lean statement](lean/Audit.lean). The target is the term of order $n^2$ for each fixed odd $k\ge5$. The implied linear error may depend on $k$.

## Check the model first

1. **Units.** Put the common apothem at $1/2$. The side length is $\tan(\pi/k)$. Splitting the polygon into $k$ triangles gives $A=k\tan(\pi/k)/4$. Lean defines this divisor using the formula. It uses planar Lebesgue measure for the area of the full convex hull.
2. **Coordinates.** A tile has one distinguished side midpoint and a normal at angle $t\pi/k$. Its center lies half a unit inward. The vertices are at radius $1/(2\cos(\pi/k))$ from the center, offset by odd multiples of $\pi/k$ from that normal. Check [the coordinate definitions](lean/OddHulls/Cells.lean).
3. **Connectivity.** In any connected arrangement of at least two tiles, choose a spanning tree and a first shared side. Rotate to make its normal horizontal. Visit the two initial tiles, then each child after its parent. Each parent side is selected by its index, and crossing it reverses the normal. This gives precisely the attachment operations in `Assembly`. Conversely each operation shares that side, so the constructed graph is connected. Other contacts can close cycles. This paragraph is the mathematical justification for the coordinate convention. A separate equivalence theorem from an abstract graph model is outside the formalization.
4. **Objective.** Check [Legal and M](lean/OddHulls/Result.lean) for the cardinality, disjoint **interiors**, and the order of union, hull and measure. After fixing the first contact and its orientation, each finite assembly has finitely many attachment choices, so the supremum agrees with a maximum when the class is nonempty. Lean works directly with the supremum. The convention for $n<2$ has no effect on the limit.

## Trace the upper and lower estimates

| Step | Manuscript | Lean |
| --- | --- | --- |
| Contact midpoints | A cell of degree $d$ contributes $d-1$ chords. | [Assembly.tree](lean/OddHulls/Cells.lean) uses a star inside each cell, with its incoming contact as the center. |
| Oddness | The farthest pair of midpoints subtends angle $\pi-\pi/k$. | [chord_length](lean/OddHulls/Cells.lean) bounds each chord by $\cos(\pi/(2k))$. |
| Directional estimate | The eigenvalues off the constant mode are negative. | [energy_le](lean/OddHulls/Kernel.lean) uses averaged projections and the distance inequality for zero-sum weights on the line. |
| From points to cells | A disk around the midpoint hull costs linear area. | [Tree.cover](lean/OddHulls/Pad.lean) adds two segments to obtain a square enclosure. |
| Zigzag | Nearly balanced run lengths use all the steps. | [The path](lean/OddHulls/Zigzag.lean) has equal odd runs and extends its final run. [Chain](lean/OddHulls/Chain.lean) proves separation and [Fan](lean/OddHulls/Fan.lean) gives a lower bound by triangles. |

For $n\ge 2k+2$ the formal estimates are

$$
\alpha_k(n-2k-2)^2\le M_k(n)\le\alpha_k n^2+16n/A.
$$

Expanding the left side verifies the claimed order of error. The finite constants differ from the paper. The proof does not require equality of those constants.

## Limits of verification

The main asymptotic theorem, legal construction and the two displayed formal bounds are checked. The near-maximal branching and direction-balance observations in Section 5 of the note (pages 4 to 5) are informal. The Python checks are floating-point tests of the paper's construction. Neither the tests nor the Section 5 results enter the Lean proof. Priority, external review and classification of all exact maximizers remain outside the claim.
