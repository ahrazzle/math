# Candidate counterexample to Kurz's Conjecture 3

See the later [paper proof](../../results/missing-119/README.md), which bypasses this computation. This is the preliminary computational investigation. The central unresolved review question is whether the search includes every possible polycube. It is separate from the manuscripts and the root verifier.

At n = 119 the conjecture on p. 66 of [Kurz](https://arxiv.org/abs/2612.18485v1) predicts m = 16, i.e. six times the hull volume is 730. No corresponding shape appeared among the 596 surviving profiles. This would disprove the general interval claim if the search is exhaustive. An independent implementation is warranted before announcing a disproof.

## Reproduce

Use a C++17 compiler and Python 3.9+. From this directory run

```sh
g++ -std=c++17 -O3 -D_GLIBCXX_ASSERTIONS search.cpp -o /tmp/polycube119
/tmp/polycube119 > /tmp/profiles119
python3 -B check.py < /tmp/profiles119
```

Compare with [expected.json](expected.json). The search printed 14,864 possible layers, 33,776 transitions, 15,764,269 recursion nodes and 596 surviving profiles. Each record describes a sequence of runs by length and by vertices of the polygon of lower corners. The final calculation uses all run endpoints and exact supporting planes from the upper-spectrum test. The histogram's m is always measured relative to 119, including for profiles with extra lattice points. The test allows some disconnected configurations. False positives are harmless for an exclusion.

## Proposed completeness argument to audit

Read Sections 1 and 5 of the paper in `results/polycube-volumes`. Orient a proposed polycube with smallest bounding box a by b by h, where 2 ≤ a ≤ b ≤ h. A planar box would give m divisible by three. Thus h ≥ 5. Write D for total layer defect, and V for the sum of the absolute changes in the four boundary coordinates of the layer rectangles over all successive layers. Then D ≤ 4 and D + V ≤ 5.

Indeed a change is necessary since 16 is not a multiple of three. The layer inequality gives 3D + 2 ≤ 16. For each slab with lower-corner polygon Q and end polygons Q₋, Q₊ containing Q, put K = Q + unit square and likewise at each end. The area gain at each end is at least the sum of coordinate-width gains by expanding the unit-square summand. Twice the mixed area gain at this layer is at least the sum of those width gains at both ends by bilinearity and monotonicity of the remaining term 2V(Q₋,Q₊) − 2 area(Q). Each boundary change is counted exactly once in the gains. Thus 3D + 3V ≤ 16.

Saturate each horizontal layer by adding all lattice points of its lower-corner hull. This preserves the volume and adds at most two cells by the defect formula. The resulting number N is 119, 120 or 121. Its excess relative to N is 16 − 6(N−119). All perpendicular coordinate layers remain nonempty. The layer inequality still applies since only nonemptiness is needed. In particular the sum of doubled perpendicular section hull areas in each direction is at most 2·119 + 4, as used in the final filter.

Each lower-corner hull is a rectangle with up to four convex chains of nonaxial edges at its corners. For a segment count the two directions. Each edge with positive absolute components u,v consumes u+v−gcd(u,v) ≥ max(u,v) in defect. Thus a corner chain of cost j cuts out at most j² lattice points, by the horizontal and vertical extents of its cut with the boundary endpoints retained. Across all layers at most 16 points are lost from the layer bounding rectangles after saturation. Their total area in cells is at most 121+16=137.

In any layer of dimensions x by y, expanding its bounds to the whole projection uses at most the boundary variation, so a+b−x−y ≤ 5. Hence xy ≥ a+b−6. If b ≥ 15 then the total is at least 15(2+15−6) > 137. If a ≥ 8 then x+y ≥ 11 and each dimension lost at most five with total loss at most five, giving xy ≥ 8·3 and total at least 8·24 > 137. This justifies the deliberately loose bounds a ≤ 7, b ≤ 14.

The function gen enumerates all corner chains of cost at most four in decreasing absolute slope order. The function make intersects their half-planes with the rectangle, deduplicates convex hulls and computes actual defects. Axial segments and points are available in thin rectangles. Check the treatment of segments and the sorting of edge slopes especially carefully.

The transition search enumerates the four signed boundary shifts within the remaining variation bound. Consecutive layers must overlap in projection. Area and mixed-area terms are evaluated by integer determinants and the support formula. The recursion takes maximal runs of identical hulls and integrates over each entire run between its joint end hulls. Only lower bounds are used to reject profiles. It charges every extra lattice point with six units of excess relative to the original cell count. Finally the two perpendicular defect tests reduce the list before exact volume evaluation.

## Positive control

The earlier candidate n = 71, m = 16 is attainable. Take three full 3 by 5 layers, one layer clipped at the upper right by a unit diagonal and one layer clipped at that corner by a diagonal of length two in each coordinate. In lower-corner coordinates use 0 ≤ x ≤ 2, 0 ≤ y ≤ 4 and x+y ≤ 6,6,6,5,4 respectively in the five layers. There are 71 cells. The previous n = 71 search detected this example. Check that a generalized enumerator recovers it before trusting exclusions.
