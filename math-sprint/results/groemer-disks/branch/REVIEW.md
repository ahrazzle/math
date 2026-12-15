# Review guide for Supplement V

## Geometric proof

1. Check that the chosen Delaunay trimming preserves both legs, a connected graph and the angle condition on surviving internal edges. Verify the effective count and the treatment of chord losses using the parent paper §§2–4 and 15.
2. In §4 the strict count propagates only while the remaining charge is positive. The immediate child after the last charged peel need not be a simple disk. Confirm that connectedness rules out opposing requests at a chord before using the uniform cap.
3. In §§6–8 the full base coefficient on a restored triangle is essential. Its opposite angle can be obtuse. For other exterior faces only the lower perimeter coefficient 1.366 is used. Verify the special allowances on radial edges between two I faces.
4. In §10 trace each transfer on the four exterior neighbors of the exceptional sevenfold vertex. In §12 verify both signs of the marked estimate. The signed angular correction keeps its sign while the transferred price reverses sign.
5. At exactly L steps use the improved 2.70 edge lemma with the parent mixed-cap comparison before using the stronger absolute angle estimate. The deletion history starts at the creation of a specific gap. A later growth can only come from deleting an edge of the current gap. Check the reconstruction of the missing site by reflection.

## Numerical proof

* [The rational audit](checks/audit.py) checks endpoint values, initial price slopes, the table against its LaTeX version and four failures. The previous allowance 0.448 is too high for the budget. An allowance 0.438 fails on a right triangle. A plateau at 0.2815 fails on sides 3.1, 2, 2. The old lower bound 0.399 for a right deletion fails at 1.37.
* [Common cap](checks/local.py) uses 72,786 boxes. [Transfer checks](checks/transfer.cpp) use 362,041 and 4,532,035 boxes. These include the earlier shared-base estimates. [Alternate cover](checks/alternate.py) uses 4,402,606 boxes and the shortest length as scale. The two Python programs share directed arithmetic from [Supplement II](../outer/checks/bounds.py). C++ implements its own arithmetic. Both transfer proofs use the same [integer table](../critical/checks/prices.txt). The program (transfer.cpp, line 209) also tests the inequality V + 2.7Δ − B + T(x) + T(y) ≥ 0, which is not in the paper's mode-1 list; this only strengthens the check.
* The comparison at j = 2 has lower bound 3.01566928… versus a permitted budget below 3.01527. The 0.0015 gap is already included in this budget.

## Formal boundary

[Branch.lean](lean/Branch.lean) uses the parent's mesh and the transfer permutation of [Endpoint.lean](../critical/lean/Endpoint.lean). Theorems `short_walk`, `at_top`, `at_R` and `interval` explicitly state their assumptions. `Payment` (Branch.lean, line 286) uses the same `Match`, which is inhabited exactly when c − d ≤ E and is not linked to the mesh, so `HasPayments` (line 347) is equivalent to assuming one of seven numerical energy bounds. The priced lists with a locally valid cost for each face, and their local inequalities, are paper and interval-arithmetic content. The proof of `over` performs cancellation and gives a strict inequality for each case. Positive perimeter slack permits replacing the restored energy increment by the value at 1.37. The formal deletion proof derives the chord prices from the trigonometric profile and deals with the first growth event within `Fan137`.

The main outstanding formal task is constructing the mesh, payments and angular sector data from an arbitrary finite set of coordinates. The library also relies on external arguments for the existence of the extremal packings, Pick-type geometry and the identification of the one-cut mesh with a deleted corner. The verification scripts do not certify these paper steps. No custom axioms or proof placeholders were used.
