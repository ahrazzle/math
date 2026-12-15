# Review guide

Read [the draft](paper/paper.pdf) alongside [Kurz, arXiv:2612.18485v1](https://arxiv.org/abs/2612.18485v1), pp. 73–85 and 109. The two new arguments use the potential, sharp corner estimate and classical chain in that paper. Neither needs a classification of extremal polyiamonds.

## Paper proof

* In §2 distinguish tree degree from cell-graph degree. A leaf deletion preserves a spanning tree and reduces the number of leaves by at most one at the sizes in question. Corollary III controls the increment from the smaller pair. In a smallest counterexample the increment is nonpositive because the gaps are integers. For repeated types delete a leaf whose apex is lowest in the specified functional. No uniqueness of the lowest apex is necessary. Check both inequalities on the truncated quadratic in (1).
* In §3 take the selected orientation to be down by reflection. Keep the actual intermediate support estimate W from Lemma 8.5 for the chosen tree, as allowed in Proposition L5. Check the three cases of the cost g including the subtraction of one when the type is repeated. All up cells stay fixed during down-leaf deletion.
* In Lemma 3 the surviving singleton is added last. The support line of the sum K + Δ perpendicular to the apex direction contains an entire unit edge. The other two classes cannot move it. When the singleton does not move it either, its contribution to the visible-edge sum is zero although at least one was allowed. Check this in the coordinates x + y of Lemma 8.4. The corner proof works even if the selected apex is already on the hull.
* In §4 compare W before and after deletion. There is only one case that needs the unit saving. Then apply (1) to exclude multiplicity three at equality. For the 13-cell tree each of four up cells has degree three, so each class occurs four times. In §5 the eight-cell example is due to Kurz.

## Formal comparison

[PolyiamondLeaves.lean](lean/PolyiamondLeaves.lean) pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Inspect `Data` before reading `leaf_excess`. Instantiate X on paper with all pairs of a figure of at least two cells and a spanning tree. The Boolean index denotes orientation and the three Fin indices denote the edge classes. The two orientation counts sum to the number of leaves.

| Lean field | Required geometric fact |
| --- | --- |
| classicalBound | Twice equation (1), the weaker part of Proposition L5 |
| budget | Lemma II and the nonnegativity of the third width deficit |
| erase | Deletion of one chosen leaf, the new leaf count, Corollary III and the lower-apex observation for repeated types |

The code proves the induction over size and the full multiplicity argument from these fields. For `apex_bound` and `apex_sharp`, A and B are the areas before and after deletion. R is the original support difference on the up hull. The field `saved` is the implication from the improved corner bound on the smaller pair. The geometry, including this saving, is outside Lean. [Audit.lean](lean/Audit.lean) lists seven declarations. Each should report exactly propext, Classical.choice and Quot.sound. See [verification.json](../../verification.json). The separate leanchecker command in the root README replays this module against its imports. There is no standalone export.

## Numerical comparison

[enumerate.py](checks/enumerate.py) generates figures with their spanning-tree incidence masks, up to translation only. It recomputes the hull area before and after each deletion, compares the slack with the gap and tests the singleton saving in the applicable smaller pairs. It also counts violations of the unrestricted version. The second enumeration reconstructs all high-leaf pairs from their internal trees. The core and the added leaves are uniquely determined by the final tree. The tests are supplemental and use no inputs from the other polyiamond project.
