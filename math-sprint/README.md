# Convex hulls and lattice geometry

**[Start with the closing report](FINAL.md)** for the main claims, formal scope, failed approaches and verification instructions.

## Snapshot 13 · Two ranges for finite disk packings

**[Unrestricted disk packings through ρ = 1.37](results/groemer-disks/branch/paper/paper.pdf)**. Supplement V identifies the proposed minimizers immediately after R = (1+√3)/2. For every exceptional size the only minimizers in this next interval come from removing a 120° corner from a Groemer packing of one more site. A second theorem excludes every shorter trimmed walk by a uniform positive margin for R ≤ ρ ≤ 1.37. [Proof collection](results/groemer-disks/branch/reading-copy.pdf) · [Reproduction](results/groemer-disks/branch/README.md) · [Formal scope](results/groemer-disks/branch/REVIEW.md)

**[Full packing lattices through ρ ≈ 10.035115](results/groemer-disks/lattice/paper/paper.pdf)**. Supplement VI gives an exact proposed formula using at most L+1 candidate indices. It includes a sharp change in primitive directions at 120 sites. The larger range requires the additional lattice hypothesis. [Witness generator](results/groemer-disks/lattice/checks/frames.py) · [Reproduction](results/groemer-disks/lattice/README.md) · [Formal scope](results/groemer-disks/lattice/REVIEW.md)

Both proofs use external geometry and computation. The Lean files certify parts of the proofs. Neither result has undergone independent peer review. The two constants in the lattice theorem were already in the literature. No assertion of priority is made. For local agents, use each supplement's verify.sh in addition to the root catalog checks. Earlier status reports below are historical.

## Snapshot 12 · The sharp universal radius for equal disks

**[Read the new theorem](results/groemer-disks/critical/paper/paper.pdf)** or open the **[bookmarked 77-page proof collection](results/groemer-disks/critical/reading-copy.pdf)**. The proposed first change of minimizers across all sizes occurs at ρ = (1+√3)/2. The earlier range statements below are superseded by [Supplement IV](results/groemer-disks/critical/README.md). It uses [Supplement III](results/groemer-disks/defects/README.md) for the one-step case. Supplement V (Snapshot 13) extends the description through ρ = 1.37. The minimizers for arbitrary ρ above 1.37 are still unknown in this work.

The [single-file Lean source](results/groemer-disks/critical/lean/Extras/EndpointStandalone.lean) includes the parent disk project and four supplements. Read the [formal scope](results/groemer-disks/critical/REVIEW.md) before making claims. The geometric construction and the interval arithmetic are outside Lean. These drafts need independent review.

**For local agents** follow [the additional verification commands](results/groemer-disks/critical/README.md#review-and-reproduce) after checking the root catalog. The catalog covers the primary projects. The four disk supplements each have separate checks. The progress log is chronological.

**[Snapshot 11 supplement](results/groemer-disks/outer/README.md)** adds two necessary conditions for a competing hull at the corner radius. [Read the 11-page paper](results/groemer-disks/outer/paper/paper.pdf) and [review the scope](results/groemer-disks/outer/REVIEW.md). This supplement is outside the catalog report. After building the parent disk project, run `bash results/groemer-disks/outer/verify.sh` separately for the interval proofs, controls, PDF and 21 additional Lean audits. The full problem at the corner radius remains open in this work.

**[Minimum hulls of equal disks](results/groemer-disks/paper/paper.pdf)** proposes a proof of the [Böröczky–Ruzsa conjecture](https://doi.org/10.1007/s00454-006-1277-4) for every number of disks. The first exceptional size is 121 disks, with proposed minimum area 74 + 203√3 + π. The same argument gives exact minima for edge-connected regular polygons with 12, 18, 24 or any multiple of six sides above six. The draft extends the disk result to expansion radii √3/2 < ρ ≤ (16−5√3)/6. The two explicit 121-center hulls in Figure 4 on page 34 cross at (1+√3)/2. [Lean checks the crossover](results/groemer-disks/lean/GroemerDisks/Corner.lean). At ordinary sizes the upper bound improves to (8−3√3)/2. Sections 9–13 and 20 give the proposed exact contact recovery window at every size and the second distinct hull area for regular dodecagons whenever it exists. At 13 cells the usual area gap triples. [Lean checks the small lattice table](results/groemer-disks/lean/GroemerDisks/Small.lean). [Try 31 centers](results/groemer-disks/README.md#exactly-when-the-recovery-window-doubles), where the gap doubles. [Lean proves the lower bound and equality on certified polygonal walks](results/groemer-disks/lean/GroemerDisks/Coordinates.lean) and checks an explicit 121-center construction. The geometric construction of certificates for arbitrary point sets remains on paper. Start with the [calculator and graph decoder](results/groemer-disks/README.md) and [review guide](results/groemer-disks/REVIEW.md).

**[Shortest hulls of six through ten disks](results/disk-perimeters/paper/paper.pdf)** treats five sizes in [Schürmann's perimeter conjecture](https://doi.org/10.1007/s00454-002-0747-6). The proposed minimum perimeters for unit disks are 8 + 2√3 + 2π, 12 + 2π, 14 + 2π, 12 + 2√3 + 2π and 16 + 2π respectively. The argument bounds how much of an edge several interior centers can see. Sections 6 and 7 give a [triangular lattice benchmark](results/disk-perimeters/lattice.py) through 53 and identify an exact change of optimizer on that lattice at exceptional sizes. [Examples and checks](results/disk-perimeters/README.md).

**[Lattice hexagons and binary quadratic forms](results/hexagon-forms/paper/paper.pdf)** gives a proposed bijective proof for Kurz §II.11 problem 5. It pairs form classes with sixfold symmetry orbits and preserves content. Try [the 38-cell example](results/hexagon-forms/README.md) or inspect the [single-file Lean proof](results/hexagon-forms/lean/Extras/HexagonFormsStandalone.lean).

**[Counting the maximizers in every dimension](results/perfect-polycubes/paper/paper.pdf)** gives a proposed answer to Kurz §II.11 problem 1. A directed cycle on the coordinate axes is exactly the obstruction to perfection in a tight polycube. The free and rotation counts have degree 3d−3 on residue classes modulo 2d. The [calculator and classifier](results/perfect-polycubes/README.md) include examples.

**[Classifying maximum-area polyiamonds](results/polyiamond-claim/paper/paper.pdf)** gives a proposed answer to Kurz §II.11 problem 2. Every maximizer of at least six cells is a prescribed row with up to four arms and possibly one extra cell. A shortening argument reduces the classification to [an exact computation through 84 cells](results/polyiamond-claim/README.md).

**[Two bounds for leaves](results/polyiamond-leaves/paper/paper.pdf)** addresses the two remaining leaf questions on page 109 of Kurz. The short proofs work for arbitrary spanning trees. This is the easiest starting point for independent review.

**For volume spectra see [the small spectrum, §8](results/small-spectrum/paper/paper.pdf) and [the companion interval theorem](results/from-twenty/paper/paper.pdf).** Together the drafts give a proposed classification of every convex hull volume of a face-connected polycube in dimension three. Section 9 gives a shorter proof of the 69-cell obstruction with a kernel-checked scalar calculation.

The [six-segment paper](results/gori-six/paper/paper.pdf) treats arbitrary lengths in three dimensions. The [seven-segment paper](results/gori-seven/paper/paper.pdf) covers equal and sufficiently close lengths in three and four dimensions. The earlier [connected segments paper](results/gori-two/paper/paper.pdf) addresses [Gori's 2007 conjecture](https://doi.org/10.68381/jca14005) in all dimensions when there are exactly two more segments than dimensions. Its first page gives the ordering argument. The next two pages give an optimal volume formula.

## Results

Research drafts on [Sascha Kurz, Part II, §§II.4–II.6, II.8 and II.10](https://arxiv.org/abs/2612.18485v1). A polycube is a finite collection of unit lattice cubes connected by full faces. The integer m is six times the volume its convex hull adds to the n cubes.

| Draft | Main claim | Lean coverage |
| --- | --- | --- |
| [Disk perimeters](results/disk-perimeters/paper/paper.pdf) | Exact minima for 6 through 10 disks | Reduced visual angles, long-edge arithmetic, quadrilateral cutoffs and sums given the side bounds |
| [Disk packings](results/groemer-disks/paper/paper.pdf) | Every minimizer is a Groemer packing. Application to Kurz problem 6 for multiples of six sides from 12 onward | Coordinate bound and equality given a drawing, 121-point construction, lattice hulls, 31-point obstruction, small frame table and conditional stability and weighted estimates |
| [Hexagons and forms](results/hexagon-forms/paper/paper.pdf) | A direct bijection for the class number identity, including imprimitive classes | Bijection, fiber counts, content, primitive lift, Gauss reduction and identity given Dickson's representation |
| [Counting maximum hulls](results/perfect-polycubes/paper/paper.pdf) | Classification and counting formulas in all dimensions, with explicit tables through dimension four | Slice width identity including the integral, monotonicity and core size arithmetic |
| [Maximum-area polyiamonds](results/polyiamond-claim/paper/paper.pdf) | Claim C, Conjecture A and a strengthening of C′ under the equality and leaf hypotheses | Signed path words and the numerical steps of the induction |
| [Two bounds for leaves](results/polyiamond-leaves/paper/paper.pdf) | Ψ minus area is at least the leaf count minus six. Every leaf of an equality pair is apex-sharp | General induction assuming the geometric inequalities and the scalar apex argument |
| [The small spectrum](results/small-spectrum/paper/paper.pdf) | All m ≤ 19 for n ≥ 12. Census for n ≤ 11. First unexpected gap at n = 69, m = 19 | Kernel computation for the scalar profiles, support estimates and several arithmetic reductions |
| [Six connected segments](results/gori-six/paper/paper.pdf) | Convex path maximizer for all six prescribed lengths in 3D. Unit maximum 2 | Normal form implication and polynomial estimates |
| [Seven connected segments](results/gori-seven/paper/paper.pdf) | Unit maxima about 3.2636183 in 3D and 0.7010521 in 4D. Extension to nearby lengths | Two projections, plane estimate, threshold comparison |
| [Connected segments](results/gori-two/paper/paper.pdf) | An optimal convex path and sharp variational formula for n = d+2 segments with prescribed lengths | Sign and stationarity implications |
| [A prime obstruction](results/missing-119/paper/paper.pdf) | Exact classification of m = 16 for n ≥ 12. First gap for m = 16 at n = 119 | Discrete width estimates, prime criterion for construction parameters, case reductions and end losses |
| [Every excess from twenty](results/from-twenty/paper/paper.pdf) | Every m from 20 to the maximum for n ≥ 12 | Three-width argument, index adjustment, capacity and cap bounds |
| [Three small gaps](results/polycube-volumes/paper/paper.pdf) | Necessary and sufficient conditions for m equal to 10, 11 or 13, and rigidity for 10 | The projection inequality and consequences |
| [Filling the upper volume spectrum](results/upper-spectrum/paper/paper.pdf) | All gaps from zero to ⌈(n−1)/3⌉+3 below the maximum for n ≥ 9. All values from U(n) to the maximum for n ≥ 144 | Arithmetic for the top interval and for a fixed modulus |

These are AI-generated candidate proofs. They have not undergone independent peer review. Priority is unconfirmed. The geometric theorems have only partial Lean coverage. See each result's README and REVIEW for the exact scope.

## Count maximizers

```sh
python3 -B results/perfect-polycubes/count.py 3 13
python3 -B results/perfect-polycubes/count.py 4 1000000
```

The proposed count at 13 cells in three dimensions is 2,189 under all lattice symmetries and 4,185 under rotations and translations.

## Query the proposed spectrum

Run any of the following commands from this folder.

```sh
python3 -B spectrum.py 69
python3 -B spectrum.py 69 19
python3 -B spectrum.py 70 19 --cells
python3 -B spectrum.py 144 60000 --cells
python3 -B test_spectrum.py
```

The one-argument form lists all missing excesses between zero and the maximum. For 69 cells these are 1, 2, 4, 7, 10, 13 and 19. The second argument tests a single excess. The target 433/6 at 69 cells contradicts the first clause of Conjecture 3 if the proof stands. The separate prediction near the maximum survives.

For a positive instance, `--cells` materializes the lower corners and checks connectivity, and exact volume either on the cells or on the generating paths whose hull the added cells stay inside. In the path construction the program measures the generating paths by integer supporting planes, then grows inside their unchanged lower-corner hull. An absence is a consequence of the draft classification. Read the proof before relying on one. The program uses trial division for small excesses, and materializing a witness takes at least linear space in the number of cubes.

## Reproduction

See [AGENTS.md](AGENTS.md) for the single-result workflow and mathematical review checklist.

Use Python 3.9+, g++ with C++17 support, Git, elan, TeX Live with TikZ, Latin Modern, microtype and booktabs, and Poppler. Each result has an independent Lake project. Fetch its pinned dependencies before the first full check.

```sh
(cd results/disk-perimeters/lean && lake exe cache get)
(cd results/groemer-disks/lean && lake exe cache get)
(cd results/hexagon-forms/lean && lake exe cache get)
(cd results/perfect-polycubes/lean && lake exe cache get)
(cd results/polyiamond-claim/lean && lake exe cache get)
(cd results/polyiamond-leaves/lean && lake exe cache get)
(cd results/small-spectrum/lean && lake exe cache get)
(cd results/gori-six/lean && lake exe cache get)
(cd results/gori-seven/lean && lake exe cache get)
(cd results/gori-two/lean && lake exe cache get)
(cd results/from-twenty/lean && lake exe cache get)
(cd results/missing-119/lean && lake exe cache get)
(cd results/polycube-volumes/lean && lake exe cache get)
(cd results/upper-spectrum/lean && lake exe cache get)
python3 -B verify.py all
```

The verifier also accepts `checks`, `lean` and `paper`, and the optional flag `--result upper-spectrum` or another result ID from the catalog. The Python checks use the standard library. The polyiamond base, small census and seven-segment comparison compile and run their C++ sources in temporary directories. Require a zero exit and JSON with `ok` true. The output states which checks ran. A pass certifies those checks alone.

For the hexagon proof see the [additional module replay and single-file checks](results/hexagon-forms/README.md). See also the [disk area single-file proof](results/groemer-disks/lean/Extras/GroemerDisksStandalone.lean). The following additional module checks passed. Repeat each replay in its own process.

```sh
(cd results/groemer-disks/lean && python3 -B standalone.py --check && lake env lean Extras/GroemerDisksStandalone.lean && bash replay.sh)
(cd results/disk-perimeters/lean && LEAN_NUM_THREADS=1 lake env leanchecker --verbose DiskPerimeters)
(cd results/perfect-polycubes/lean && LEAN_NUM_THREADS=1 lake env leanchecker --verbose PerfectPolycubes)
(cd results/polyiamond-claim/lean && LEAN_NUM_THREADS=1 lake env leanchecker --verbose PolyiamondClaim)
(cd results/polyiamond-leaves/lean && LEAN_NUM_THREADS=1 lake env leanchecker --verbose PolyiamondLeaves)
```

Each command should exit zero and name the module being replayed. These commands cover the local module against its imports. They are separate from the root verifier.

The package is a standalone research snapshot, organized to fit the user's [math collection](https://github.com/mgpai22/math) at revision `6a6ba7b3121370622f4315c78812261c4af949c0`. When integrating, merge catalog entries and adapt the collection's verifier to these distinct formal targets. Keep the existing collection files and history. No commits or remote changes are part of this snapshot.

## Discovery search

[The preliminary search at n = 119, m = 16](investigations/gap-119/README.md) motivated the prime obstruction paper. That paper's proof is independent of the search. The investigation comes with separate reproduction instructions and is excluded from the main verifier.
