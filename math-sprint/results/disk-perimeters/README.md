# Shortest hulls of six through ten equal disks

[Paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/DiskPerimeters.lean) · [Audit](lean/Audit.lean) · [Review guide](REVIEW.md) · [Exact examples](checks/visual.json)

**Research draft, unrefereed.** Schürmann’s [Conjecture 10](https://doi.org/10.1007/s00454-002-0747-6) predicts that a triangular lattice configuration attains the shortest perimeter through 53 disks. This draft addresses the five cases from 6 through 10. A recent [arXiv article](https://arxiv.org/abs/2608.06513v1) proves the five-disk case. No claim of priority is made.

## Proposed exact values

Minimize the perimeter of the convex hull of the union of n closed unit disks in the plane with disjoint interiors. The middle column gives the equivalent center problem with minimum separation rescaled to one.

| n | Scaled center perimeter | Unit disk hull perimeter |
| --- | --- | --- |
| 6 | 4 + √3 | 8 + 2√3 + 2π |
| 7 | 6 | 12 + 2π |
| 8 | 7 | 14 + 2π |
| 9 | 6 + √3 | 12 + 2√3 + 2π |
| 10 | 8 | 16 + 2π |

For the first three examples start with a center and six neighbors on the triangular lattice. For six, remove one neighbor. For eight, add the sum of two consecutive neighbor vectors. The vertices in the JSON use basis (1, 0), (1/2, √3/2) in the scaled problem. Double both coordinates for unit disks. A regular heptagon with its center also attains the eight-disk value. For nine use the coordinates from `python3 -B lattice.py 9`. For ten add (0, 1) to that list.

The proposed lower bound uses the sum of the angles under which interior centers see one boundary edge. Each center must accumulate a full turn over the boundary. This couples several interior centers without searching contact graphs. A separate long-edge argument and a quadrilateral area estimate handle the eight-point case. The seven-point argument gives uniqueness up to isometry. The other four cases assert the value alone.

Sections 8 and 9 give the arguments for nine and ten centers. They bound how many points can see a side at a large angle. For nine, a piecewise linear bound on the total angle distinguishes edges of lengths 1, √3 and 2. For ten, one line suffices once the possible side lengths are restricted using area.

## Triangular lattice benchmark

Sections 6 and 7 make a separate comparison with centers restricted to a triangular lattice. For 3 through 53 the [calculator](lattice.py) gives the exact minimum center perimeter under this restriction and an attaining set of axial coordinates. Starting in this directory, run

```sh
python3 -B lattice.py 53
```

At 53 the scaled center perimeter is 10 + 7√3. The enclosing lattice hexagon has 24 unit steps. Restricting to the shortest possible enclosing hexagon of 23 steps misses this example. The complete set of 51 checks runs inside checks/visual.py.

With center spacing restored to two, let ρ be the expansion radius for the area problem. At exceptional sizes the best triangular lattice configuration changes at **ρ = (1+√3)/2**. For example, run `python3 -B ../groemer-disks/minimum.py 122 --centers` and remove one 120° corner. The resulting 121 centers beat every Groemer candidate above this radius. The [companion drafts](../groemer-disks/README.md) propose unrestricted Groemer optimality for √3/2 < ρ ≤ (16−5√3)/6 at all sizes and up to (8−3√3)/2 at ordinary sizes. Supplement IV (`groemer-disks/critical`) proposes that (1+√3)/2 is sharp, and Supplement V extends the description through 1.37.

## Verify

From the snapshot root use Python 3.9+, elan, the pinned Mathlib cache, TeX Live and Poppler.

```sh
python3 -B verify.py all --result disk-perimeters
```

Require exit zero, ok true and mode all. For individual checks in this folder run

```sh
python3 -B checks/visual.py
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose DiskPerimeters
```

The Lean file has 21 audited declarations. These include the angular calculation for the three-observer reduction and the sums over the boundary for nine and ten conditional on the side estimates and winding. The geometry leading to those estimates remains on paper. The verifier checks the declared scope and reproduces the test results. See [REVIEW.md](REVIEW.md) for details.
