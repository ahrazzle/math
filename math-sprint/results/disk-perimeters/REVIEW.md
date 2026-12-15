# Review guide

## Question and source

[Schürmann 2002, Problem 2 and Conjecture 10](https://doi.org/10.1007/s00454-002-0747-6) asks about minimum perimeter, distinct from the area of the disk hull. [Ayala Hoffmann and Henry Vilaxa, arXiv:2608.06513v1](https://arxiv.org/pdf/2608.06513v1) treat five disks in Theorem 6.1. The earlier [ropelength paper](https://arxiv.org/abs/math/0103224) also discusses this circle packing problem. Literature searches through Exa, Firecrawl and arXiv are incomplete indicators of novelty. The unrestricted perimeter result covers 6 through 10. Sections 6 and 7 address separate triangular lattice questions. Schürmann already discusses computing lattice optima. We make no priority claim for their values.

## Critical proof checks

1. The observations for a single edge require all endpoints and all observers to be mutually separated by one, with all observers strictly on one side. The unit comparison circle has its center on that same side. At d=2 the center lies on the baseline. A limiting observer there excludes other strictly inside observers.
2. If two observers are on the same side of the vertical through the comparison center, reflect the nearer direction before the rotation argument. Otherwise rotating the first point toward A need not lower its height. Reflection preserves its visual angle and the endpoint conditions. Its angular separation from the other observer increases while staying below π. The two-end rotation argument uses the fact that moving only one extreme slightly suffices.
3. For three strictly inside points, check the strict angular gaps at the center. They give M > π/2, making the extreme observers more than d apart. After the endpoint contacts are fixed, any slack to the middle observer permits a local improvement. The chain is convex by the mean squared distance argument. Verify the two isosceles deductions and the half-angle signs.
4. For an edge longer than two, use the largest observer angle. The two subedges can have opposite signs as seen from a second observer. One may drop negative terms only after excluding points in the splitting triangle, so the signed angle sum is exact. The bisector may meet the altitude instead of the base. Both cases are covered.
5. Check the count of boundary points including collinear centers. For the four-sided case at n=8 there are four interior centers. Any three suffice. Rescaling to perimeter seven preserves all separations. The side order for the majorization step is decreasing, independent of the cyclic order used for the area bound.
6. In §6 measure area in units of a fundamental parallelogram. Check the signs of the determinants in the chain replacement and the boundary correction from Pick’s theorem. A nonempty sector can save at most one extra step beyond its lattice point gain. For 53 check the two extra points removed beside a deleted corner. The script uses rational bounds for √3 to compare all possible step counts and integer squared lengths to verify the witnesses.
7. In §7 restore the spacing to two. Check the factor of two in the perimeter discount, the strict positivity of both coefficients in the specified interval and the restriction to full lattice hexagons at equality. In the exceptional case increasing n by one preserves L and kills divisibility of D by nine. The existence input from Böröczky and Ruzsa is essential. This comparison excludes no competing configurations outside the triangular lattice.

8. In §8 check the annular spacing argument. At 70 degrees a point in the minor sector can occur. The height and endpoint bounds put it within radius 0.4, so the minor sector and the small central disk together contribute at most one point. For d above two the four spanning points of the cap enclosure are separated by at most one. Verify the entire upper arc too. Strict containment is essential.
9. For the long sides, verify the split against all three conditions (5). The largest angle bounds t. Endpoint tests on a sloping line require the second derivative in e, not just convexity for fixed e. Angles are in degrees in §8 except for the radian arguments τ and v. For the final sum at nine, the integer number of terms above √3 is essential. At ten the weaker affine bound suffices. Check that the reflected hull and the hull with an added triangle have perimeter no greater than the respective exterior walks.

## Formal coverage

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The self-contained module DiskPerimeters and its 21 declared audits are pinned by the files under lean. Every audit returned only propext, Classical.choice and Quot.sound. The separate single-thread kernel replay passed. No proof from another project is imported.

* pair_spacing and pair_angles prove the spacing and chord implications from the distance formula and chord estimates.
* three_sine, three_angles, cot_ends, two_ends and triple_bound prove the estimate on the reduced chain from the angle ranges, side and angle relations. Inspect view and the explicit premises of triple_bound.
* long_edge, split_cover and long_comparison prove bounds on the sum of the two lengths, the quadratic margin and the final long-edge comparison.
* three_winding, quadrilateral_cutoffs and majorization check the indicated scalar deductions. The final inverse sine table is checked by rational arithmetic in Python.
* sector_spacing, cap_chord, split_nine and final_knot check the annular cosine bound, the upper cap distance to a foot, the base angle condition and the last radian comparison.
* bonus_sum and nine_turns prove the finite sum argument from equation (4) and the winding inequality, with the prescribed cardinalities. affine_side and ten_turns prove the simpler bound and its summation. These use abstract real-valued lengths and angular sums. In particular Lean does not prove (4) on configurations.

The passage from configurations to these inequalities, observer maximization, signed winding, coverage, classical packing and area theorems, and the final perimeter result have no end-to-end Lean proof. The lattice theorems are on paper.

## Computation

The reference script uses only the Python standard library. Exact checks use integers and fractions for the lattice witnesses, Oler substitutions, half-angle margins, cutoffs, and table. The lower bound on π comes from alternating series in Machin's formula. Independent numerical tests evaluate angles by atan2 on 8,000 random configurations, contact families including strictly interior triples, near equality and same-side reflections. The extra tests for §8 use 12,000 random configurations and 603 symmetric contacts. They use floating-point tolerances. They are stress tests, not a finite proof of a continuous statement. The supplemental rational margins for the area parameter in the companion paper share the numerical check. Compare against checks/visual.json.

An exploratory continuous search found false leads for 38 and 53 centers. Both were triangular lattice arrangements missed by the preliminary baseline. This search plays no role in the proofs.
