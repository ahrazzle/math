# The sharp universal radius for Groemer disk packings

[11-page paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/Endpoint.lean) · [Single-file version](lean/Extras/EndpointStandalone.lean) · [Review guide](REVIEW.md) · [Verification](verification.txt)

**Proposed threshold**  R = (1+√3)/2 ≈ 1.3660254. This supplement combines the preceding disk drafts with an exclusion of the last possible shortened walks. It addresses the circular case of [Schürmann's Problem 1](https://doi.org/10.1007/s00454-002-0747-6) through the first change of minimizers. The general problem for all parameters and all convex bodies remains open here. Independent review is needed.

## Statement

Let C be the hull of n ≥ 2 planar points at mutual distances at least two. Write B for the unit disk, L = ⌈√(12n−3)⌉−3 and D = (L+3)²+3−12n. Put ε = 1 when D = 9ⁱ(3s+2) for integers i ≥ 1 and s ≥ 0, and ε = 0 otherwise. A Groemer packing uses the full vertex set of a side-two equilateral triangulation of C or a straight chain with spacing two. Count a segment twice in its perimeter.

For √3/2 < ρ ≤ R the proposed minimum of area(C+ρB) is

**πρ² + 2√3(n−1) + (2ρ−√3)(L+ε).**

Groemer packings with perimeter 2(L+ε) attain this. The only additional minimizers occur at R when ε = 1. Delete one 120° corner of a Groemer packing of n+1 sites and perimeter 2L. This deletion strictly improves on the formula for every ρ > R at each such size. The first exceptional size is 121. The [two explicit 121-site competitors](../lean/GroemerDisks/Corner.lean) have cost difference (ρ−R)(2√3−6).

## Review and reproduce

The paper uses the [main draft](../paper/paper.pdf), [Supplement II](../outer/paper/paper.pdf) and [Supplement III](../defects/paper/paper.pdf). The open-case statements in those files describe earlier stages of the argument. The [first supplement](../paper/radial.pdf) provides context. The papers and scripts are research drafts. See [REVIEW.md](REVIEW.md) for proof dependencies, local counterexamples and the exact boundary of formalization.

Run these commands **from this directory**. Requirements are Bash, Python 3, g++ with C++17, signed 128-bit integers and UBSan, diff, pdfLaTeX with TikZ, pdftotext and the parent's pinned Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
(cd ../lean && lake exe cache get && lake build GroemerDisks)
bash ../radial.sh
bash ../outer/verify.sh
bash ../defects/verify.sh
bash verify.sh --alternate
python3 -B ../lean/standalone.py --check
python3 -B bundle.py --check
(cd ../lean && lake env lean ../critical/lean/Extras/EndpointStandalone.lean)
```

The command `bash verify.sh` alone suffices for the new interval checks of Supplement IV once the parent is built; the inequalities it uses from Supplements II and III need `outer/verify.sh` and `defects/verify.sh`. The optional flag runs the slower Python implementation as well. Each command must exit zero. The paper's prices must match [the integer table](checks/prices.txt), the JSON and box counts must match the saved outputs, the PDF text must match and all 13 Lean axiom reports must match. The catalog report at the archive root covers the main manuscript separately. The additional supplements each have their own checks.

## Additional tools

* [alternate.py](checks/alternate.py) rechecks the same local inequalities with different coordinates and grid precision. To divide the work, run `python3 -B checks/alternate.py 0`, then repeat for 1 and 2. Compare with [alternate.txt](checks/alternate.txt).
* [discovery.py](checks/discovery.py) recovers candidate prices by adding constraints to a linear program on sampled triangles. It is optional. With NumPy 2.3.5, SciPy 1.17.0 and `OPENBLAS_NUM_THREADS=1` it reproduced the exact table on this system. Different solvers can find other optima. The interval proof relies only on the supplied integers.
* `python3 -B reading_copy.py /tmp/groemer.pdf` uses PyMuPDF to concatenate the five papers and check all page texts.
* `python3 -B bundle.py` joins the parent standalone source with the four supplements. Its Lean imports require only Mathlib. The source includes conditional formal results and the precise definitions of their assumptions.

## Combined copies

The [bookmarked reading copy](reading-copy.pdf) puts this result first and appends the main manuscript and Supplements I–III. All 77 page texts were compared to the component PDFs. The [6,738-line Lean bundle](lean/Extras/EndpointStandalone.lean) compiled on Lean 4.36.0. Its [74 printed axiom reports](lean/Extras/audit.txt) cover selected main results plus all four supplements. Compare the log with the final command above. These are additional checks, separate from the parent project's full audit.
