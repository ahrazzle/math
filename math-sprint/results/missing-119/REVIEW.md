# Review guide

The [source](https://arxiv.org/abs/2612.18485v1) concerns face-connected polycubes. The number 16 is the excess after multiplication by six. It lies inside the proposed interval at 119 cells since even the planar pair of arms attains 10,443. The manuscript makes no infinitude claim about simultaneous primes.

## Human checks

1. Sections 2 and 3 use saturation only inside a planar hull. It preserves the complete convex hull and the original interlayer contacts. Check the diagonal segment convention, the decomposition of each corner loss, and the treatment of points and segments in the mixed area formula.
2. The missing-side count and the total variation are two separate lower bounds on E. They are never added. The integer joint area terms are distinct from the mixed terms. A mixed gain is used at most once per slab.
3. In Section 4, a projected cell can receive both marks. The proof uses one allowance in each transverse axis. The original contacts make the projection connected in this case.
4. Check the case split at N = n+1 and n+2 before specializing to N = n. In Section 6 the opposite-end triangles are distinct contributions even at height two. Section 7 allows either layer to be the smaller in area until nesting has been proved. The final shared diagonal is forced by containment.
5. The last box has four nonempty columns because its height is at least 31 and only five cells are absent. The two end vectors can sum to fewer than five because of interior holes. Section 9 includes the two even residue classes and three successive factorizations for odd n. The check at n = 71 is a useful control because the first two primes alone do not imply a gap.

## Formal boundary

The canonical file is [MissingVolume.lean](lean/MissingVolume.lean). The two independently restated declarations in [Audit.lean](lean/Audit.lean) spell out the inequalities and parameter families.

| Checked declarations in MissingVolume | Interpretation |
| --- | --- |
| missing_sides, side_variation | Discrete concavity and endpoint domination give both inequalities used for one signed support coordinate. Integration between integer heights is on paper. |
| exceptional_bounds, first_exception | All exceptional n ≥ 12 are at least 119 and congruent to 23 modulo 24. The triple at 119 exists. |
| parameter_iff | Exact equivalence of the arithmetic construction parameters with failure of the prime condition, for all n ≥ 12. |
| no_three_factors, constant_width | Product obstructions and the minimum area difference in the constant-width case. |
| same_end, opposite_ends, two_layers | Arithmetic implications after supplying the geometric estimates. |
| five_missing | No two end losses with total missing length at most five can sum to 14. |

The audit checks thirteen declarations, counting the two restatements. Each uses only propext, Classical.choice and Quot.sound or a subset. The verifier checks the exact list for each declaration. The omitted parts include the continuous estimates, the geometric reductions that supply the arithmetic hypotheses and geometric realization of the five families. The proof of the complete classification remains on paper.

## Independent calculations

The dependency-free Python suite compares the prime test with direct parameter enumeration for 12 ≤ n ≤ 100,000, obtaining 49 exceptional sizes. It checks all sizes through 256 and a five-size window around each of the first eight exceptions, for 272 realized volumes and eight predicted gaps. It also measures all 121 ordered end profiles of minimum zero and sum at most five. All volume tests use oriented supporting facets of the full cube-corner hull.

The [earlier profile search](../../investigations/gap-119/README.md) suggested 119. Its pruning rules are unnecessary for this proof. An Exa and Firecrawl literature check using the title, arXiv identifier and polycube spectrum terminology did not establish priority.
