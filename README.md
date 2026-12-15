# Mathematical research notes

Research drafts on convex hulls of polycubes, polyiamonds, regular polygons, equal disks and connected segments, by Shishir Pai. The odd-polygon paper is also published at [shishirpai.com/math](https://shishirpai.com/math). To cite it, use [CITATION.cff](CITATION.cff) or DOI [10.5281/zenodo.25248163](https://doi.org/10.5281/zenodo.25248163). The proofs and Lean formalizations were produced with the AI system Astra 6.3. Each draft has a LaTeX paper, a Lean 4 project that checks part or all of the argument, and Python checks. None of the drafts has been peer reviewed. Each result's `REVIEW.md` states exactly what Lean checks and what is a paper argument.

## Projects

| Project | Main result | Lean coverage |
| --- | --- | --- |
| [odd-polygon-hulls](odd-polygon-hulls/README.md) | Sharp asymptotic hull area for odd-sided regular polygons | The main asymptotic theorem |
| [groemer-disks](groemer-disks/README.md) | Minimum convex hulls of unit disks: every minimizer is a Groemer packing (above one million disks, given Dickson's 1927 theorem) | All-size lower bound and rigidity for arbitrary finite sets of centres at distance at least 2, attainment through one million centers |
| [math-sprint](math-sprint/README.md) | Fourteen drafts on polycube volume spectra, polyiamonds, lattice hexagons, disk perimeters and connected segments, plus five disk supplements | Partial, per result |

## Where to start

1. [Latest disk proof](groemer-disks/results/groemer-disks/paper/paper.pdf) and [its verification instructions](groemer-disks/README.md). This is the most recent Lean project for the unit-disk question. It supersedes the sprint's formal coverage for the main disk result. Lean proves its all-size lower bound and rigidity for arbitrary finite sets of real centres at distance at least 2, and attainment through one million centers. The identification of that objective with hull area is the classical Steiner formula, outside Lean. At ordinary sizes the lower bound and its equality case are Wegner's 1986 theorem; the new content is the exceptional sizes and a uniform verified proof. The paper explains the external facts used for the general case.
2. [Sprint report](math-sprint/FINAL.md) and [research log](math-sprint/PROGRESS.md). These describe the original ten-hour effort, including failed approaches and open questions. The report predates the later disk verification. The sprint's disk folder also contains supplements that the newer proof does not cover.
3. [Odd-polygon project](odd-polygon-hulls/README.md). Its Lean project proves the main theorem, and an independent kernel checker accepted it.

## Sprint papers

- [Three small gaps in the volume spectrum of polycubes](math-sprint/results/polycube-volumes/paper/paper.pdf)
- [Filling the upper volume spectrum of polycubes](math-sprint/results/upper-spectrum/paper/paper.pdf)
- [A prime obstruction in the convex hull spectrum of polycubes](math-sprint/results/missing-119/paper/paper.pdf)
- [Every polycube excess from twenty to the maximum](math-sprint/results/from-twenty/paper/paper.pdf)
- [The small convex hull spectrum of polycubes](math-sprint/results/small-spectrum/paper/paper.pdf)
- [Connected systems of d+2 segments](math-sprint/results/gori-two/paper/paper.pdf)
- [Maximizing the convex hull of six connected segments](math-sprint/results/gori-six/paper/paper.pdf)
- [The convex hull of seven equal segments in three and four dimensions](math-sprint/results/gori-seven/paper/paper.pdf)
- [Counting polycubes of maximum convex hull volume](math-sprint/results/perfect-polycubes/paper/paper.pdf)
- [Classifying polyiamonds of maximum convex hull area](math-sprint/results/polyiamond-claim/paper/paper.pdf)
- [Two bounds for leaves of polyiamonds](math-sprint/results/polyiamond-leaves/paper/paper.pdf)
- [A direct correspondence between lattice hexagons and binary quadratic forms](math-sprint/results/hexagon-forms/paper/paper.pdf)
- [Minimum hulls of equal disks via angular defect](math-sprint/results/groemer-disks/paper/paper.pdf)
- [Shortest hulls of six through ten equal disks](math-sprint/results/disk-perimeters/paper/paper.pdf)

## Review status

In December 2026 six independent AI review passes read every paper, Lean statement and check script, and every Lean project was rebuilt and its axioms audited. They found no false headline claim and no hidden `sorry` or extra axiom. They found citation gaps, imprecise scope statements and one wrong constant in a lemma of the sprint disk paper (the argument holds with the corrected value). These are fixed. This is not peer review: each result's `REVIEW.md` lists what Lean checks and what remains a paper argument.

## Verify

Each project has its own pinned toolchain, verification script and documentation. All three use Lean v4.36.0 and the same Mathlib revision. Run each verifier from its project directory and read the project's README first.

```sh
cd odd-polygon-hulls && python3 verify.py all
cd math-sprint && python3 -B verify.py all
cd groemer-disks && python3 -B verify.py all
```

A Lean build needs [elan](https://github.com/leanprover/elan), several gigabytes of disk for Mathlib, and about 16 GB of memory. The paper checks need pdfLaTeX and Poppler. Each verifier prints a JSON report and exits with code zero only when every requested check passes.

## License

[MIT](LICENSE). The adapted Lean code in `odd-polygon-hulls` keeps its own [MIT notice](odd-polygon-hulls/results/odd-polygon-hulls/lean/OddHulls/LICENSE-Gaur).
