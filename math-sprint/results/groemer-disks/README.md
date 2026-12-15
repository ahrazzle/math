# Minimum hulls of equal disks via angular defect

[Paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/GroemerDisks.lean) · [Audit](lean/Audit.lean) · [All proofs in one file](lean/Extras/GroemerDisksStandalone.lean) · [Review guide](REVIEW.md)

**Candidate proof of Böröczky and Ruzsa's Conjecture 1.4** in [Note on an inequality of Wegner](https://doi.org/10.1007/s00454-006-1277-4), numbered 1.5 in the [author manuscript](https://www.renyi.hu/~carlos/wegner.pdf). The result is unrefereed and partially formalized. Priority is unconfirmed.

## What is claimed

Arrange n unit disks in the plane with disjoint interiors to minimize the area of their convex hull. For n ≥ 2 let

```text
L = ceil(sqrt(12n − 3)) − 3
D = (L+3)² + 3 − 12n
ε = 1 if D = 9ʲ(3m+2) with j ≥ 1 and m ≥ 0 integers, otherwise 0.
```

The proposed minimum area is π + 2√3(n−1) + (2−√3)(L+ε). Every minimizer has a center hull tiled by equilateral triangles of side two with precisely the centers as vertices, or is a segment with consecutive spacing two. Its perimeter is 2(L+ε), counting a segment twice.

Wegner settled the ε=0 cases. Böröczky and Ruzsa found the exceptional numbers and produced the Groemer candidates in every size. The proposed proof excludes every competing configuration for ε=1. It rounds all directed edges with the same shift and uses a determinant sum to rule out the exceptional perimeter. The first case is 121 disks, with area **74 + 203√3 + π**. There can be several minimizing shapes.

## A sharp recovery threshold

Suppose a configuration of labeled disks has hull area Δ above the predicted minimum. **If Δ < 2−√3, join precisely the center pairs whose distance is strictly below 2√2.** Section 9 proves that this recovers the contact graph of a minimizing packing. The labels fix that packing up to isometry. For all pairs the actual distance minus its model value is between −10Δ/7 and (2√2−2)Δ/(2−√3).

Section 10 identifies every failure at the endpoint. Exactly the Groemer packings with one extra perimeter step fail there. The graph then has one edge too few. Three disks in a straight line show sharpness. For a noncollinear example, arrange seven disks in adjacent triangular lattice rows of four and three. The strip has eleven contacts and the minimum has twelve.

Try the [exact rational decoder](recover.py) on [121 slightly displaced centers](near121.json) in shuffled order.

```sh
python3 -B recover.py near121.json
echo '[[0,0],[2,0],[4,0]]' | python3 -B recover.py
```

The first example gives 323 edges, a matching graph, and 121 axial lattice sites in input order. The second gives two edges and fails matching exactly at the cutoff. Input is a JSON array of coordinate pairs. Integers, decimals and quoted fractions are read exactly. The program rejects overlaps. It compares squared distances with eight, propagates triangles across common edges, and checks the candidate's convex hull, graph and lattice count. A match outside the strict area window by itself carries no guarantee on distance distortion. The output also encloses Δ − (2−√3) by two integer numerators over a common denominator. An interval straddling zero is reported as unresolved.

## Exactly when the recovery window doubles

The first example is **31 disks**. A minimizing lattice polygon has 17 boundary steps. Eighteen steps would require 72 to equal x²+3y²+3z², which is impossible by descent. A 19-step polygon exists. The challenge is to rule out an earlier failure for centers anywhere in the plane. Sections 12 and 13 use a second cotangent bound and an estimate on how far the contact directions can spread.

For every n ≥ 14 put p = L+ε. The draft gives the following sharp rule.

```text
D₊ = (p+4)² + 3 − 12n
g = 2 if D₊ = 9ʲ(3m+2) with j ≥ 1 and m ≥ 0 integers, otherwise 1
```

Graph recovery and the distance estimates hold for Δ < g(2−√3). At equality the failures are exactly Groemer packings with p+g steps. This is a threshold for recovery. Disk hull areas themselves vary continuously. For full-side connected regular dodecagons of apothem one the same g(2−√3) is the exact gap to the **second distinct hull area**. It is attained by aligned copies of those same packings. Among sizes 14 through 161 the gap doubles at 31, 55, 67, 85, 100 and 139. For n = 11 the congruence rule by itself misses a small-size obstruction.

```sh
python3 -B second.py 31 --centers
python3 -B second.py 121
python3 -B checks/second.py
python3 -B checks/prices.py
python3 -B checks/notches.py
python3 -B checks/small.py
```

[second.py](second.py) gives both perimeters, both supporting polygons and optionally both lists of sites in axial coordinates. A zero-length side repeats a vertex. The earlier decoder reports its interval relative to the uniform threshold 2−√3 even when the window doubles or triples.

### The small sizes

Section 20 of the [paper](paper/paper.pdf) completes the proposed sharp graph windows and dodecagon second areas. For n ≥ 3 multiply the row g by 2−√3 to obtain the gap. The same number is the disk area excess where the strict distance test first fails.

| n | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Best frame steps | 3 | 4 | 5 | 6 | 6 | 7 | 8 | 8 | 9 | 9 | 10 |
| Next frame steps | 4 | 6 | 8 | 10 | 7 | 8 | 9 | 9 | 11 | 10 | 13 |
| g | 1 | 2 | 2 | 2 | 1 | 1 | 1 | 1 | 2 | 1 | 3 |

At 13 the optimal perimeter has 10 steps. Both 11 and 12 are missing. The second dodecagon area is **12 tan(π/12) + 26 + 11√3**, with a 13-step frame. The mixed-orientation and long-edge arguments on pages 36–38 exclude nonlattice competitors within this allowance. At 4, 5 and 6 a square of side two with zero, one or two external equilateral triangles attains the second area. For two triangles use opposite sides. At 4 the straight chain ties the square. For two cells only one area exists and the disk test first fails at center distance 2√2.

```sh
python3 -B second.py 13 --centers
python3 -B second.py 5 --centers
```

The field `second_steps` counts lattice steps for a second-area frame. It is null at 5 and 6. The field `square` uses Cartesian coordinates where a pair [a,b] represents a+b√3. [Small.lean](lean/GroemerDisks/Small.lean) checks the table of frame counts and gives actual frame realizations. It also checks parts of the 13-point inequalities. The general geometric argument is in the paper. The quantitative distance bounds for large sizes are separate from these graph cutoffs.

## Regular polygons

As a corollary the draft answers [Kurz II.11 problem 6](https://arxiv.org/abs/2612.18485v1) for every multiple of six sides from 12 onward, for every n. The two families have different boundary costs. Write R = 1 if 12 divides k and R = sec(π/k) if k is 6 modulo 12. The claimed minimum in cell units is

```text
1 + [2√3(n−1) + (2R−√3)(L+ε)] / [k tan(π/k)].
```

Section 7 gives the additional proof needed for the second family. Section 11 also gives an area gap. For apothem one, every nonminimizer costs at least 12(2−√3)/k above the minimum in physical area. Equality requires k = 12 and a Groemer center packing with one extra boundary step. The seven-cell strip realizes equality. Divide the gap by k tan(π/k) to use cell units. The general question for other side counts remains.

## Weighted perimeter

Sections 8 and 14–19 extend the proposed disk result to Schürmann’s [maximum parametric density problem](https://doi.org/10.1007/s00454-002-0747-6). Keep unit disk centers separated by at least two. Measure the area of their center hull expanded by radius ρ. For √3/2 < ρ ≤ (16−5√3)/6 the very same configurations minimize this area, with proposed value

```text
πρ² + 2√3(n−1) + (2ρ−√3)(L+ε).
```

The proposed all-size interval includes its upper endpoint **(16−5√3)/6 ≈ 1.223291**. At ordinary sizes (ε=0) it extends to **(8−3√3)/2 ≈ 1.401924**. The earlier estimates in §§8 and 14 reached 1.066987 and 1.133975. Below √3/2 the minimizing configurations are straight contact chains for positive ρ by the classical Thue–Groemer inequality.

### Where the optimizer can change

For n=121 the two configurations in Figure 4 on page 34 have 121 centers each. Write A and P for the area and perimeter of the hull of their centers.

| Configuration | A | P |
| --- | --- | --- |
| Groemer packing with 37 steps | 203√3 | 74 |
| 122-point frame with a corner removed | 205√3 | 68 + 2√3 |

The second objective minus the first is (ρ−R)(2√3−6), where R=(1+√3)/2 ≈ 1.366025. Thus at every ρ>R the Groemer packing loses. [Corner.lean](lean/GroemerDisks/Corner.lean) checks these two coordinate sets and the sign change with no drawing input. Run `python3 -B checks/notches.py` to reproduce the seven-sided hull and local stress tests. The [companion paper, §7](../disk-perimeters/paper/paper.pdf) gives the exact transition within the triangular lattice.

Theorem 20 treats **every** exceptional n and the class of packings with exactly L boundary steps after trimming. At R they cannot beat the Groemer value. They can tie it only by this corner deletion from an (n+1)-point Groemer packing with L steps. Here L counts edges in the final boundary walk, including both occurrences of a bridge. It need not equal the number of sides of the original hull. Theorem 21 treats all packings up to the smaller endpoint (16−5√3)/6. The remaining question is whether some competitor wins between that endpoint and R. Any strict improvement at R would require 1 to 13 fewer steps than L. Supplements III to V in `defects/`, `critical/` and `branch/` extend this interval to 1.2710, to R = (1+√3)/2, and to 1.37; the statements here describe the state before those supplements.

The proof in §15 pays for angular defects across successive layers. In §§16–18 a sharper bound for L−1 steps comes from the full angle sum at a degree-five interior vertex and some of its neighbors. Section 19 analyzes the angular gap left by a cut when b=L, including later cuts at the same vertex.

### Supplement on the outer layer

[Four-page note](paper/radial.pdf) · [LaTeX](paper/radial.tex) · [Lean calculations](lean/Extras/Radial.lean)

At R the outermost layer has a stronger cost if every boundary fan contains at most three triangles. Let K be the total deficit from degree six at interior vertices and h the number of chords. A strict improvement over the Groemer value would require K ≤ h or a boundary vertex with a fan of at least four triangles. The supplement leaves both possibilities open. Run `bash radial.sh` in this directory after building Lean. This supplemental check is separate from the catalog.

## Reproduce an attaining packing

[Exact axial coordinates](centers121.json) · [Scalable diagram](packing121.svg)

![A triangular lattice packing with six labeled side lengths](packing121.svg)

```sh
python3 -B minimum.py 121
python3 -B minimum.py 121 --centers
python3 -B minimum.py 121 --sides 18
python3 -B checks/packing.py
python3 -B checks/rounding.py
python3 -B checks/decoder.py
python3 -B checks/figure.py --check
python3 -B minimum.py 121 --centers | diff - centers121.json
```

The first command gives 37 steps and cuts (22,10,10,9). Start with a triangular lattice triangle of side 22 lattice steps and cut off corner triangles of sides 10, 10 and 9. Keep boundary vertices. Output coordinate (i,j) denotes (2i+j, √3 j). The area string is exact. The script draws on Kurz §II.10 for the change of variables that makes the integer search small. The reported formula is the draft's prediction.

## Verify

From the snapshot root, with the pinned Lean environment and Mathlib cache ready, run

```sh
python3 -B verify.py all --result groemer-disks
```

Require exit zero and JSON with ok true and mode all. For a separate check in this result's directory run

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
python3 -B standalone.py --check
lake env lean Extras/GroemerDisksStandalone.lean
bash replay.sh
```

The main Lean result [GroemerDisks.Plane.coordinates](lean/GroemerDisks/Coordinates.lean) proves the all-size lower bound and both directions of equality for a polygonal walk given a Drawing certificate. It evaluates the actual shoelace sum and length of the walk. [Plane.first_optimum](lean/GroemerDisks/Inverse.lean) compares any such certified 121-center competitor with explicit, separated lattice points whose convex hull and objective Lean checks. The same file proves an attainable 19-step frame and the 18-step obstruction at 31. [Mesh.second_window](lean/GroemerDisks/Window.lean) verifies the strict two-unit step and edge estimates under a star hypothesis.

The construction of the certificate for every finite point set, the identification with Euclidean measure, the general arithmetic existence input, and parts of the stability and polygon arguments remain on paper. The disk project contains 309 audited declarations. [Prices.lean](lean/GroemerDisks/Prices.lean) proves the sharp angle deficit estimate. For 1 ≤ ρ ≤ 2−√3/2 the weighted bound on a mesh uses one extra layer estimate in a specific exceptional case. [Notch.lean](lean/GroemerDisks/Notch.lean) proves cut rigidity under two angle estimates. [Sector.lean](lean/GroemerDisks/Sector.lean) proves the weighted conclusions for the larger radii on meshes given the layer, marked-vertex and fan hypotheses. Their geometric proofs remain on paper. Read [the review guide](REVIEW.md) for the precise hypotheses, commands and limitations.
