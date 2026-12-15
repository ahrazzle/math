# Review guide for Supplement II

## Dependencies and the unresolved case

Read the [main manuscript](../paper/main.tex) §§2–4 and 14–19. The local smallest-angle and mixed-cap estimates there, the all-layer count and the geometric passage from a drawing to the peel tree are mathematical inputs. The [first supplement](../paper/radial.tex) gives context for the original price on radial sides. Section 4 of the new note supplies the argument needed here. The [arithmetic criterion](https://doi.org/10.1007/s00454-006-1277-4) fixes which sizes are exceptional.

The new work gives necessary conditions in the b < L case at the corner radius. It does not classify all retained complexes, improve the universal radius of §16 by itself or resolve Schürmann's entire problem. In particular the remaining cases include a high fan in a deeper layer with two adjacent I triangles and paths where K < h.

## Review the mathematical steps

1. Verify the integer saving at a split in §2. Joining two child capacities needs only two additional steps. A repeated exterior vertex also saves a step. The remaining interior is connected, so in §3 no all-exterior triangle pairs with two chord demands.
2. Check the base and radial cap assignments separately. The child price cancels a parent price only on that child's exterior edge. A bridge may have two I faces and no child J. A chord is paid using a different estimate. Sign errors here can give an unjustified gain.
3. For the one high vertex in §6, the two end I faces use one reduced cap each. All intermediate I faces use two. The child demand is reserved before charging the common tip.
4. For a restored face in §7, b decreases by one and **E increases by T+1**. The earlier idea of using just 4α(j+1) fails against the corrected upper bound j+2. The proof keeps the excess of the restored face. Its exposed base stays uncapped. The root remains simple and only the restored tip leaves its exterior.
5. Check every ancestor-closed set in §8 conceptually, including the full tree. A radial edge between like types contributes twice, with opposite signs for I,I and J,J. An ancestor whose K−h is negative cannot be silently omitted.

## Reproduce and challenge the numerical bounds

* [bounds.py](checks/bounds.py) covers the root angle estimates. The functions use floor and ceiling, sine and cosine Taylor intervals, and Machin's formula with rational sums.
* [bridge.py](checks/bridge.py) covers both signs for each of two transfer prices and the separate chord inequality. The parameter r = 2/a compactifies the unbounded side length. At a zero lower endpoint the sentinel 8 bounds saturated function values only. It is not a geometric upper bound for the side.
* [controls.py](checks/controls.py) certifies two failures. At angle 2.15 radians with equal legs two, rate 1.97 fails for the stated second transfer price. Two right isosceles triangles meeting along a radial hypotenuse also invalidate discarding the missing radial credits. The failures are local, not counterexamples to the global conjecture.
* The box counts are counts of tests including internal subdivisions. The proof requires the small-angle and side-two cube estimates in Section 9 (pages 9–10). Matching counts alone cannot validate a mistranscribed inequality.

## Formal scope

The [Lean file](lean/Outer.lean) imports the parent project. Its 21 public declarations cover the capacity and budget inequalities, a shared-side cancellation, fan comparisons, explicit bounds on the deletion profile and its chords, conditional telescoping for any finite list of priced layers, and the chord, prefix and length comparisons. The geometric assignment of prices is not a Lean input constructed from coordinates. Lean does not verify the Python programs. Its audit allows only propext, Classical.choice and Quot.sound.

Run `bash verify.sh` and require exit status zero. The script recompiles the file and compares every public theorem's printed dependencies. Also inspect hypotheses in the source. Keep the parent manifest and avoid merging generated build files.
