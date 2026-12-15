# Review guide

## Start with the 69-cell test

Check the definition of a connected polycube against [Kurz, Part II, §§II.6 and II.11](https://arxiv.org/abs/2612.18485v1). Verify 433 = 6 × 69 + 19 and that 19 lies inside the proposed interval. The quickest route in the draft is §§3–4 through Lemma 3 followed by §9. This route is independent of the large spectrum table, earlier searches and the companion upper-range theorem.

1. Filling the lattice points in the hull of lower corners preserves that hull. Preserve original contacts, without presuming the enlarged set connected.
2. Check the signed support integrals and the mixed areas of the lower-corner sections. The two estimates for E apply separately. Count each slab's mixed term once, including when neighbouring cores are segments.
3. With no full layer, check the restriction to five levels of charge one. An unequal adjacent pair exists because five does not divide 69. With a full layer, check the nesting and the nine-cell tip bound.
4. Compare §9 with [Scalar69.lean](lean/Scalar69.lean). The width parameters in the finite computation refer to solid layers. The earlier area variation estimate used lower-corner layers. Check the corner-cut bounds, all earlier starting levels in the interpolation, and the strict inequality after the first clipped layer. Natural subtraction truncates negative lower bounds at zero. This is legitimate since all prefix excesses are nonnegative. The record field `lost` is cumulative, while `tip.lost` concerns a single level. The exact flag requires identical consecutive profiles, which by nesting means identical sets.
5. The Lean kernel reduces `allTests` to true. This checks the scalar calculation on the twelve bases with b ≥ 3 and the four-column formula on the 2 × 2 base. `Scalar69.checked` uses no axioms. The reduction from geometry, the interpretation of the Boolean tests and the convex hull formula are paper arguments.

## Review the full classification

- Page 2 lists all tests. Check the fixed-excess reduction and the possibility of stretching full planes without introducing new missing points. The extension argument allows arbitrary size along each marked axis.
- [caps.py](checks/caps.py) generates missing corner unions and evaluates convex envelopes. [peel.py](checks/peel.py) removes vertices, bounds constant runs and integrates by signed pyramids. Both call [table.py](checks/table.py) for the final pairing and comparison, so the two computations share that step. The table allows extra choices of height and supplies necessary conditions.
- [tiny.py](checks/tiny.py) tests uncovered three-layer cases. The other short stacks use the paper argument. [witnesses.py](checks/witnesses.py) checks 41 seeds, expands them and tests arithmetic coverage through 10,000. The proof for all sizes is in §7. The small formulas use the precise size restrictions from the paper.
- [initial.py](checks/initial.py) rebuilds [small.cpp](checks/small.cpp), regenerates [small.json](checks/small.json) and remeasures each stored example in Python. It agrees with p. 126 at n = 3 through 11. To audit enumeration completeness, check the frontier's branch-local forbidden sites and the centroid reflections, which affect measurement only.
- For §8 also check [the companion proof](../from-twenty/REVIEW.md) and Kurz's maximum formula. The spectrum claim is for dimension three. No extension to all dimensions or infinitude of any set of prime obstructions is asserted.

## Formal coverage

[SmallSpectrum.lean](lean/SmallSpectrum.lean) proves the sampled support estimates, layer and tip arithmetic, an implication from a given separator, four cap-table reductions, seed parameter choices and selected failures. The short-stack declarations take geometric inequalities as inputs. [Audit.lean](lean/Audit.lean) restates the entire obstruction row and prints dependencies for 28 declarations including the separate scalar computation. The projection geometry, enumeration algorithms and end-to-end spectrum theorem remain outside Lean. All audited dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. See [the exact record](../../verification.json).

The project uses Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Lean, paper and checks directories are the source for this result. Rebuild from the snapshot root with the commands in the root README. No publication or external review has taken place.
