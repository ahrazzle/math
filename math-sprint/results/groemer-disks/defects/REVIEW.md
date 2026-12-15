# Review checklist for Supplement III

## Proof dependencies

Read [the main manuscript](../paper/main.tex) §§2–4, 14–19, then [Supplement II](../outer/paper/main.tex) Theorem 1. The root structure and angular inequalities are inputs. The open problem comes from Schürmann, [On extremal finite packings](https://doi.org/10.1007/s00454-002-0747-6), Problem 1. The arithmetic criterion and unit-radius conjecture are in [Böröczky and Ruzsa](https://doi.org/10.1007/s00454-006-1277-4).

1. Reconstruct every transfer in §§3–6. A triangle with three equal weights can meet all three small prices but is only certified to cover one large price. When a common edge gets cap 1.1, both occurrences need the same cap. At a boundary vertex repeated in the walk, count each missing sector separately.
2. In §7 check both exterior disk arguments for the rings about the fivefold vertex. A shared neighbor of two consecutive ring vertices can give a single triangle. More than two inward neighbors require a forbidden attachment. The last outward ring can meet the root exterior. The two large outward requests each need their own supplier.
3. For §8, check that cycles of length three and four cannot have interior vertices under the available deficit bound. When both common neighbors have degree seven, exchange the diagonal only in the abstract triangulated disk. The exchange does not assert that the other diagonal is Delaunay.
4. The final interpolation uses that the difference from the candidate is affine in ρ after canceling πρ². At j=2 the two bounds are 2.431 and 2.430, so a rounded upper coefficient greater than 0.81 would require another check.

## Adversarial checks

[local.py](checks/local.py) uses the integer trigonometric operations of [bounds.py](../outer/checks/bounds.py). Counted boxes include subdivisions. Verify the small-angle and small-cube reductions before testing any modified inequality.

[controls.py](checks/controls.py) proves two tempting stronger claims false. Side-two right isosceles triangles sharing a hypotenuse violate the proposed 0.190 allowance. An equilateral triangle of side 3.1 violates the three-price supply bound with a plateau of 0.2825. A cyclic word calculation also tests the combinatorics of 492,793,788 rooted words of lengths 7 through 32. This finite stress test allows more words than genuine planar fans. The argument for the run bound works for arbitrary lengths.

## Formal boundary

[Defects.lean](lean/Defects.lean) proves the run bounds, summation of listed triangle estimates, the one-step comparison and the improved interval for exceptional sizes between 1 and √3/2+0.405. Inspect `Input`, `Ledger`, `Estimate` and the parent `Mesh.HasFan`. The required rows and fan data are justified on paper. Lean does not construct them from a list of centers or verify the Python loop. Its audited theorems use subsets of propext, Classical.choice and Quot.sound.
