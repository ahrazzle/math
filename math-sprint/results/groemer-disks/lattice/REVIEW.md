# Checks for the lattice formula

## Scope and prior work

The reference class consists of subsets of a translate of a lattice which itself packs unit disks. Merely finding coordinates on a fine grid is insufficient. Schürmann's critical lattice reduction and the earlier bound through 3.232… are prior work. See the references on the last page. The 10.035… constant also appears in Schürmann's unrestricted large-size exclusion. The 120-site claim compares selected directions within a triangular lattice.

The exact formula in the intermediate interval and its proposed sharpness for the two primitive lengths need independent review. Exa and Firecrawl searches covered the source papers and subsequent work, including the [survey on arXiv](https://arxiv.org/abs/2005.04267). Search coverage cannot establish priority.

## Proof checklist

1. Check that one can contract the perpendicular component, then vary the Gram entry, with the same integer index set. Noncollinearity gives strict concavity of the area. Check the segment normalization separately.
2. The count m includes every lattice site of the convex hull. An unused site costs 2√3. Primitive directions are sorted within a 60° sector only. Check both determinant signs and the Pick boundary term when merging each diagonal block into an axial corner.
3. The maximum r is obtained by inverting the cost of six balanced cuts. A leftover discriminant of forbidden type can be changed by 12 by increasing one of two equal positive cuts and decreasing the other. The new cuts still fit by the bound on the shortest side. A size threshold must be checked for the enlarged polygon before applying the existence theorem.
4. For the finite proof, the witness search need only find one polygon for each pair passing the integer filter. Check the separate determinant, gcd and closure tests on the actual ordered edge list. The standalone script [inverse.py](checks/inverse.py) independently checks the number of pairs by bisection with a different loop order. A missed alternative representation in the search can cause a failure to find a witness but cannot invalidate one that passes these tests.
5. At 120 sites compare k = 35, 36 and 37 explicitly before using the quadratic estimate at larger k. In the second competitor the primitive oblique step has squared half-length seven. The independent hull script checks both sets directly, without the hexagon search.

## Formal dependencies

The Lean file imports only Mathlib. Its nine audited results are elementary inequalities for real variables and natural-number primitive coordinates. Read `primitive`, `edge`, `discard`, `room` and `sharp` first. The global lattice theorem is in the manuscript with a finite Python proof for small indices. The output of the Python programs is not imported as Lean axioms.
