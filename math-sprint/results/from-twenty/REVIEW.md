# Review guide

## Quantities and boundaries

T is six times the hull volume. The earlier upper-spectrum draft shifts this variable by 3n+18. All comparisons in this manuscript use the unshifted value. The small regime includes T = 24n−282. The finite certificate covers 24n−281 ≤ T ≤ 20,172 subject to the interval bounds. A larger T outside the small regime is handled by taking the least s with F(s) ≥ T.

## Human audit

- Verify the cap volume from the two triangles of the roof. For core height two the two end layers already touch. The retained cells must include every cap column and the two core end layers. The source's planar theorem gives the exceptional construction at m = 21.
- In the cyclic construction, distinguish the coordinate vectors from their negatives. The inverse of the three generating vectors has nonnegative entries in the strict case. When the radius L vanishes, only the origin is counted.
- For the staircase, check the branch endpoint at t = 0 or b, the choice h = d when k = 0 and the projected areas. For fixed x, shrinking the y branch and scaling the base segment at p gives a full rectangle of lattice sites connected back to the path. The two capacity estimates are alternatives and are never added.
- In Section 5 the first three gaps are realized directly. The unusable residue test therefore omits actual gaps one and two. The change of the outer parameters by three reduces the remaining step index by nine or twelve. Recheck that the resulting widths permit the new index.
- In Section 6 a set bit gives one concrete choice of a generating tree, under the geometric identities of Sections 3 and 4. The finite check relies on those identities. The smaller certificate of 870 individual shapes checks all other cases.

## Reproducible computation

The Python script uses a geometric sum of disjoint bit blocks for all pairs of staircase parameters. Each bit has index T. Its bucket records a last permitted cell count. The outer loop inserts a tree exactly at its initial cell count, preventing its use for smaller n. It counts 7,628,443 pairs reached this way, out of 7,629,313. For each of the remaining pairs, the program tests distinctness, connectivity, three nonzero extents, the presence of the origin, and exact volume via integer facet normals and planar hull areas. Duplicate records and leftover pairs fail verification. The exploratory randomized search for the small witnesses is unnecessary to verify them.

The separate cross-check uses one bit per cell count, loops through individual staircase parameters, counts the triangle by columns and constructs the complete set of cube vertices after removing redundant collinear points. It obtains the same 870 pairs. It reuses the planar hull and supporting-plane algorithm, so it is independent of the bit-block logic and the projection formula, while sharing the facet integration method.

## Lean coverage

The declarations are in [FromTwenty.lean](lean/FromTwenty.lean). The audit expands the central `Block` definition independently. The formalization proves the discrete choice of three widths, the arithmetic adjustment of an index by 9 or 12, the polynomial capacity inequalities and the cap height inequalities. It assumes the numerical bounds on the gap and other parameters proved in the manuscript. It does not encode spatial convexity, the path volume identities, the finite verification or the complete interval theorem. Five axiom reports are checked against the exact expected sets in the catalog. All are subsets of propext, Classical.choice and Quot.sound.
