# A sharp bound for separated unit-disk centers

For n ≥ 2 let L = ⌊√(12n − 4)⌋ − 2 and D = (L + 3)² + 3 − 12n. Increase L by one exactly when D = 9ʲ(3m + 2) for some integers j ≥ 1 and m ≥ 0. Call the result K. For every finite set S of n planar points at pairwise distances at least two, the theorem gives

**A + P + π ≥ 2√3(n − 1) + (2 − √3)K + π.**

A is the shoelace area of the center hull. P is its perimeter, counting a segment twice. The [paper](paper/paper.pdf) explains their relationship to the area of the convex hull of the unit disks. For n ≥ 3 equality forces a tiling of the real convex hull by side-two equilateral triangles using exactly S as vertices, with P = 2K. The two centers at n = 2 must touch at equality.

Lean proves the all-size lower bound and rigidity for arbitrary finite sets of real centres at distance at least 2. The identification of the objective with hull area is the classical Steiner formula, outside Lean. For n above one million, "every minimizer is a Groemer packing" holds given Dickson's 1927 theorem as a hypothesis of `sharp_of_dickson`.

## The first exceptional size

Here n = 121, L = 36 and D = 72 = 9·8, so K = 37. The exact minimum of the objective is **74 + 203√3 + π**. Take the [121 axial sites](checks/centers121.json) with 0 ≤ i ≤ 12, 0 ≤ j ≤ 13 and 10 ≤ i + j ≤ 22. Map (i,j) to (2i+j,√3j). The `firstFrame` in [Inverse.lean](lean/GroemerDisks/Inverse.lean) uses exactly these cuts.

## Declaration map

All entries below are in `GroemerDisks.Plane.Net`. See the [verification boundary](REVIEW.md).

| Entry | What the kernel checks |
|---|---|
| [disk_inequality](lean/GroemerDisks/Universal.lean) | Every separated input with n ≥ 2 satisfies the bound, with equality iff UnitMesh. No drawing or certificate is required. |
| [geometric_rigidity](lean/GroemerDisks/Groemer.lean) | For n ≥ 3, even a weak improvement forces equality, the prescribed perimeter and an actual Tiled convex hull. |
| [minimum_121](lean/GroemerDisks/Attainment.lean) | Explicit separated witness, exact value, global comparison and equality characterization. |
| [tiled_121](lean/GroemerDisks/Minimum.lean) | Every minimizing set of 121 centers has a tiling and perimeter 74. |
| [through_million](lean/GroemerDisks/Minimum.lean) | The objective has the stated minimum and all minimizers satisfy the conclusion, for each n from 2 to 1,000,000 inclusive. |
| [sharp_of_upper](lean/GroemerDisks/Minimum.lean) | The same statement at any n ≥ 2 given one separated configuration at or below the claimed value. |
| [sharp_of_dickson](lean/GroemerDisks/Minimum.lean) | The same statement for all n ≥ 2 assuming only the classical representation theorem for nonnegative integers. |

## Checks

From this directory run `python3 -B checks/test.py` and `python3 -B checks/generate.py --check`. The first uses separate integer arithmetic to test the construction and recompute the 121-site hull. The second compares packed data to a newly generated table. Only Lean establishes the universal quantifiers over competitors.

For the modular proof, from the lean directory run `lake build`, `lake env lean Audit.lean` and `bash replay.sh`. For the single file run `python3 standalone.py --check` and `lake env lean -DautoImplicit=false Extras/GroemerDisksStandalone.lean`. The full automated command is in the [root README](../../README.md).
