# Ten hours of discrete geometry

15 December 2026 · Closing report · Research drafts for independent review

## Three results to review first

1. **A proposed counterexample to Kurz, Part II §II.6, Conjecture 3, first assertion.** For 119 face-connected unit lattice cubes the predicted missing convex hull volume is 365/3. Its excess m = 6(volume − 119) is 16. The manuscript reduces this gap to the primality of 61, 31 and 41. The [prime obstruction paper](results/missing-119/paper/paper.pdf) is the shortest direct route to the claim. The [small spectrum paper](results/small-spectrum/paper/paper.pdf) gives the earlier 69-cube obstruction at m = 19 and combines with [the upper range](results/from-twenty/paper/paper.pdf) for a proposed classification in dimension three for n ≥ 12. Compare the quantifiers with [Kurz v1, p. 66](https://arxiv.org/pdf/2612.18485v1). The Lean work checks discrete implications. The geometric reduction from arbitrary polycubes needs human review.
2. **A proposed all-size proof of the Böröczky–Ruzsa disk conjecture.** For 121 unit disks the proposed minimum area of their convex hull is 74 + 203√3 + π. The [main paper](results/groemer-disks/paper/paper.pdf) treats all sizes at radius one. See [Conjecture 1.4 in print](https://doi.org/10.1007/s00454-006-1277-4), numbered 1.5 in the author manuscript. The [review guide](results/groemer-disks/REVIEW.md) identifies the geometric inputs to the Lean theorems.
3. **A proposed exact rule for full packing lattices.** The [seven-page lattice paper](results/groemer-disks/lattice/paper/paper.pdf) minimizes over at most L+1 integers for any n ≥ 3 from 3/2+√3 through G = √3/(2(1+√3−√7)) ≈ 10.035115. At n = 120 an edge of length 2√7 improves on all triangular lattice hulls confined to primitive lengths 2 and 2√3 for every parameter above G. The explicit cost difference is √3−2ρ(1+√3−√7). The constants themselves occur in earlier work by Schürmann. [Generate examples and check the proof](results/groemer-disks/lattice/README.md).

## Where the boundaries are

For a center hull C and unit disk B, the parameter problem minimizes area(C+ρB) at fixed center separation two. The [unrestricted proof collection](results/groemer-disks/branch/reading-copy.pdf) proposes the exact minimum through ρ = 1.37. At exceptional sizes it predicts a change at (1+√3)/2. Above this point through 1.37, exactly the packings formed by deleting a 120° corner site of an optimal Groemer packing of one more site minimize. The proof of the first transition uses paper arguments and numerical covers. The larger parameter G in the lattice paper requires that the entire supporting lattice pack unit disks. The general unrestricted problem above 1.37 remains unresolved here.

The papers on [connected segments](results/gori-seven/README.md) address cases of Gori's Conjecture 1.9. The [disk perimeter paper](results/disk-perimeters/README.md) addresses sizes six through ten. Neither resolves its general conjecture. The remaining projects address polycube maximizers, polyiamond structure and lattice hexagons. The scope table below records the formal contribution for each.

## What failed and what was verified

* Simple extrapolation of the early polycube constructions missed gaps. The [119-cube search](investigations/gap-119/README.md) motivates the obstruction. A search failing to find a shape cannot by itself prove nonexistence.
* Keeping the original Groemer price beyond (1+√3)/2 fails at exceptional sizes. In the new comparison the old central allowance 0.448 fails to close the budget. A right triangle rules out 0.438. The replacement 0.441 and the other changed bounds are documented in [Supplement V](results/groemer-disks/branch/REVIEW.md).
* A universal two-length lattice rule beyond G fails at 120 sites. The [two hulls](results/groemer-disks/lattice/checks/sharp.json) can be checked independently by the accompanying script.
* The saved [catalog replay](verification.json) reports success for 14 projects and 454 named Lean audits. The closing pass checked the PDF hashes against that report and checked the archive contents. It did not rerun the entire ten-hour computation.
* Supplement V passed the two interval implementations and 28 new Lean audits. Its [combined Lean source](results/groemer-disks/branch/lean/Extras/BranchStandalone.lean) produced 102 selected audit reports including earlier work. Counts overlap. The formal results assume mesh, fan and transfer data. The construction of those data from arbitrary coordinates and the numerical interval proofs remain external.
* Supplement VI constructed and checked all 361,965 required small-index pairs. An independent count using bisection agreed. Its nine Lean results cover arithmetic and local inequalities. The polygon geometry and finite enumeration remain external. See the separate [V log](results/groemer-disks/branch/verification.txt) and [VI log](results/groemer-disks/lattice/verification.txt).

## Local verification

Use the pinned Lean 4.36.0 and Mathlib revision in the supplied projects. Start with [AGENTS.md](AGENTS.md) and [the catalog instructions](README.md#reproduction). The historical snapshot headings below the main README entry describe earlier stages. From the extracted math-sprint directory, check file integrity with `sha256sum -c SHA256SUMS`. For the two newest supplements run

```sh
(cd results/groemer-disks/lean && lake exe cache get && lake build GroemerDisks)
bash results/groemer-disks/branch/verify.sh --alternate
bash results/groemer-disks/lattice/verify.sh
python3 -B results/groemer-disks/lattice/checks/inverse.py
python3 -B results/groemer-disks/lattice/checks/frames.py 120 10
```

Review the exact hypotheses before citing a theorem. These are unrefereed proposals. The literature checks using Exa, Firecrawl and arXiv do not establish priority. No publication, external messages, commits or pushes were made.

## Catalog and formal scope

### [Three small gaps in the volume spectrum of polycubes](results/polycube-volumes/paper/paper.pdf)

Part II, §II.6, p. 66, Conjectures 1 and 2  

**Lean coverage**  projection inequality and its at-most-two and full-layer corollaries  

**Outside this formalization**  end-to-end volume theorem · independent mathematical review

### [Filling the upper volume spectrum of polycubes](results/upper-spectrum/paper/paper.pdf)

Part II, §II.6, p. 66, Conjecture 3, top range and the interval from U(n) to M(n) for n ≥ 144  

**Lean coverage**  balanced parameters for the top range and fixed-modulus arithmetic for B ≥ 6  

**Outside this formalization**  end-to-end volume theorem · independent mathematical review

### [A prime obstruction in the convex hull spectrum of polycubes](results/missing-119/paper/paper.pdf)

Part II, §II.6, p. 66, Conjecture 3, first assertion. Exact classification for m = 16 for all n ≥ 12  

**Lean coverage**  discrete missing-side and variation bounds, arithmetic equivalence for the five constructions, first prime triple, product and case restrictions, impossibility of end loss 14  

**Outside this formalization**  end-to-end volume theorem · independent mathematical review

### [Every polycube excess from twenty to the maximum](results/from-twenty/paper/paper.pdf)

Part II, §II.6, p. 66, Conjecture 3. All m from 20 to M(n) for every n ≥ 12  

**Lean coverage**  three consecutive widths cover the new maximum band, staircase index reduction, two capacity estimates and cap height arithmetic  

**Outside this formalization**  end-to-end volume theorem · independent mathematical review

### [The small convex hull spectrum of polycubes](results/small-spectrum/paper/paper.pdf)

Part II, §II.6 p. 66 and §II.11 problem 7 for d=3. All m ≤ 19 for n ≥ 12, small census and combined classification in §8  

**Lean coverage**  Discrete support bounds, layer arithmetic and selected exclusions. Kernel-checked finite computation for the 69-cell scalar profiles. Four table implications, seed parameter choices for 14, 16, 17, 19 and arithmetic failures  

**Outside this formalization**  end-to-end volume theorem · independent mathematical review

### [Connected systems of d+2 segments](results/gori-two/paper/paper.pdf)

Gori (2007), Conjecture 1.9 p. 53, case n = d+2  

**Lean coverage**  Conditional complementary sign and stationary trace identities  

**Outside this formalization**  geometric optimization theorem · spectral derivation · independent mathematical review

### [Maximizing the convex hull of six connected segments](results/gori-six/paper/paper.pdf)

Gori (2007), Conjecture 1.9 p. 53, case d=3 and n=6, arbitrary positive lengths  

**Lean coverage**  Comass bound in five scalar normal coordinates, Pfaffian expansion, root bounds, polynomial implications and midpoint arithmetic  

**Outside this formalization**  geometric reduction · finite case generator and checks · end-to-end volume theorem · independent mathematical review

### [The convex hull of seven equal segments in three and four dimensions](results/gori-seven/paper/paper.pdf)

Gori (2007), Conjecture 1.9 p. 53, d=3 or 4 and n=7 with equal lengths or the sufficient conditions in Sections 1 and 10  

**Lean coverage**  Squared norm after one or two corrections, principal sine estimate, scalar plane comparison, cubic test and length comparison  

**Outside this formalization**  geometric reduction · finite case generator and checks · end-to-end volume theorem · independent mathematical review

### [Counting polycubes of maximum convex hull volume](results/perfect-polycubes/paper/paper.pdf)

Part II §II.5 page 56, §II.11 problem 1 page 123, all d and n  

**Lean coverage**  Fiber width for the system of supporting inequalities, its integral, monotonicity of separately concave nonnegative deficits, core size arithmetic  

**Outside this formalization**  translation between hulls and the linear system · directed cycle obstruction and geometric classification · enumeration, degree and leading coefficient proofs · independent peer review

### [Classifying polyiamonds of maximum convex hull area](results/polyiamond-claim/paper/paper.pdf)

Part II §II.8 Claim C p. 105 and Conjectures A and C′ p. 108, §II.11 problem 2 p. 123  

**Lean coverage**  Kernel computations for the two excluded path words, block and length arithmetic, strip inheritance and six-cell potential identity  

**Outside this formalization**  geometric reduction and interpretation of the support sums · tree recursion and class recognition · end-to-end classification · independent peer review

### [Two bounds for leaves of polyiamonds](results/polyiamond-leaves/paper/paper.pdf)

Part II §II.8 p. 109, leaf excess and lonely leaves  

**Lean coverage**  Induction for the leaf bound from the geometric inputs including Proposition L5, all six multiplicity cases, and scalar implications for apex sharpness  

**Outside this formalization**  geometric instantiation of the input inequalities · support-face improvement to the corner inequality · finite test implementation · independent peer review

### [A direct correspondence between lattice hexagons and binary quadratic forms](results/hexagon-forms/paper/paper.pdf)

Part II §II.11 problem 5, p. 123 and §II.10, pp. 115–121  

**Lean coverage**  The bijection and exact weighted identity for a positive D congruent to 0 or 3 mod 4 with 9 not dividing D, given any Dickson representation and any complete system of proper representatives. Includes imprimitive forms, content, the lift to a primitive seed and exact fiber counts.  

**Outside this formalization**  Dickson's existence theorem for the diagonal ternary form · existence of a finite list of proper binary form representatives · conversion between triples and geometric hexagons · Python implementation and independent peer review

### [Minimum hulls of equal disks via angular defect](results/groemer-disks/paper/paper.pdf)

Böröczky and Ruzsa, Conjecture 1.4 in print, 1.5 in the author manuscript. Application to Kurz Part II §II.11 problem 6.  

**Lean coverage**  Coordinate shoelace lower bound and equality from vector incidence, fan census and local circle tests. Frame center counts, separation, convex hull, boundary value, inversion given a representation, 121 optimum versus certified drawings and 31 step obstruction. Conditional stability and second window. Double price for the smallest angle, weighted comparison to 2-sqrt(3)/2 with FirstLayer. Explicit 121-point corner transition. First and second frame table through n=13, with the long-pair and shared-spoke arithmetic. Unit-budget cut rigidity and critical comparison with a fan certificate. Both larger radius ranges with layer, marked-vertex and fan hypotheses.  

**Outside this formalization**  Existence of the incidence data for arbitrary center sets. Identification of shoelace and parallel body formulas with planar measure. Dickson representation theorem. · Geometric development and paths, low-degree star estimates, angular dispersion, first and subsequent layer estimates, geometric fan and marked-vertex estimates, corner completion and polygon applications.

### [Shortest hulls of six through ten equal disks](results/disk-perimeters/paper/paper.pdf)

Schürmann, Problem 2 and Conjecture 10 for n = 6 through 10. See arXiv:2608.06513 for the preceding size.  

**Lean coverage**  Angular inequalities after the two- and three-observer reductions, long-edge estimates, quadrilateral cutoffs, annular spacing, cap and local estimates, and the finite sums for nine and ten given the edge bounds and winding.  

**Outside this formalization**  geometric reductions to the observer cases and the long-edge split · planar packing inequalities, trigonometric table, complete perimeter theorem, lattice theorems and external review

