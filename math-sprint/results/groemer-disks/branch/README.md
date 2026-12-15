# After the first transition in finite disk packings

[18-page paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [95-page proof collection](reading-copy.pdf) · [Lean](lean/Branch.lean) · [Combined Lean](lean/Extras/BranchStandalone.lean) · [Review](REVIEW.md) · [Replay log](verification.txt)

## The proposed result

Take n ≥ 2 planar points separated by at least two. Let C be their convex hull, B the unit disk, L = ⌈√(12n−3)⌉−3 and D = (L+3)²+3−12n. Put ε = 1 if D = 9ⁱ(3s+2) for integers i ≥ 1, s ≥ 0, and ε = 0 otherwise. Set R = (1+√3)/2 and σ = 1.37. For √3/2 < ρ ≤ σ the proposed minimum of area(C+ρB) is

**πρ² + 2√3(n−1) + (2ρ−√3)L + ε min(2ρ−√3, √3−ρ(4−2√3)).**

A Groemer packing is a full vertex set of an equilateral triangulation of the hull with edge length two or a straight chain with consecutive spacing two. Its perimeter counts twice the length of a segment. At ordinary sizes exactly the Groemer packings of perimeter 2L attain the minimum. At exceptional sizes there are two families.

| Range | Minimizers |
|---|---|
| ρ < R | Groemer packings with perimeter 2L+2 |
| ρ = R | Both families |
| R < ρ ≤ σ | Delete a 120° corner site from any Groemer packing of n+1 sites and perimeter 2L |

Theorem 2 also gives a gap above the corner price of more than 0.0015 for **any** trimmed walk shorter than L at any size when R ≤ ρ ≤ σ. The constant applies under that combinatorial condition only. The upper limit σ is a proved range in the proposed argument. The next transition is unknown here.

The paper addresses part of [Schürmann's Problem 1](https://doi.org/10.1007/s00454-002-0747-6). It builds on the [main draft](../paper/paper.pdf). The status descriptions in prior supplements are historical. The separate [lattice case](../lattice/README.md) reaches a larger parameter under an additional assumption.

## Reproduce

Use Bash, Python 3, g++ with signed 128-bit integers and UBSan, diff, pdfLaTeX with TikZ, pdftotext, and the parent pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory run

```sh
(cd ../lean && lake exe cache get && lake build GroemerDisks)
bash verify.sh --alternate
(cd ../lean && lake env lean ../branch/lean/Extras/BranchStandalone.lean) > /tmp/branch.audit
diff -u lean/Extras/audit.txt /tmp/branch.audit
```

The flag runs the slower second cover using three Python processes. For the principal cover alone run `bash verify.sh`. Require zero exit codes. The verifier checks the table, local bounds, box counts, counterexamples, PDF text, standalone source assembly and all 28 new Lean audits. For earlier results see [the previous instructions](../critical/README.md#review-and-reproduce) and [the parent project](../README.md). The root catalog and supplement checks have separate scopes.

Use `python3 -B reading_copy.py /tmp/collection.pdf` with PyMuPDF to combine the six manuscripts and verify their page texts. All 95 pages matched the original files. The combined Lean file compiled and emitted [102 axiom reports](lean/Extras/audit.txt). It includes the earlier disk results and Supplement V. Supplement VI uses its own Lean file.

This is a computer-assisted research proposal. The Lean result is conditional on geometric and transfer data. Independent review is needed.
