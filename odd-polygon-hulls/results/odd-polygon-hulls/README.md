# Sharp asymptotic hull area for odd-sided regular polygons

[Paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Lean project](lean/) · [Single-file proof](lean/Extras/OddHullsStandalone.lean) · [Scope review](REVIEW.md) · [Verification](../../VERIFY.md)

**Source question.** Sascha Kurz, [*Polyominoes with maximum convex hull*](https://arxiv.org/abs/2612.18485v1), Part II §II.9, p. 112 and §II.11, problem 3. This result addresses the leading coefficient for odd $k$. The exact maximum for arbitrary finite $n$ remains a separate question.

Let $M_k(n)$ denote the largest convex hull area of a connected edge-to-edge arrangement of $n$ regular $k$-gons with disjoint interiors, in units of one polygon's area. For each fixed odd $k\ge5$,

$$
M_k(n)=\alpha_k n^2+O_k(n),\qquad
\alpha_k=\frac{\cos^2(\pi/(2k))\cot(\pi/k)\cot(\pi/(2k))}{k^2}.
$$

For pentagons this gives $\alpha_5\approx0.1532624$. The [formal theorem](lean/OddHulls.lean) establishes this asymptotic for a supremum over explicit assemblies. The construction and upper estimate both appear in Lean. The manuscript is unrefereed, and the repository makes no claim of independent priority verification.

## Reading paths

- **For a mathematical review**, read the [five-page note](paper/paper.pdf). Start with the counting argument in Section 2 (page 2) and check the matching construction in Section 4 (pages 3 to 4). [REVIEW.md](REVIEW.md) gives a short correspondence between the geometric and formal definitions.
- **For a formal review**, read [the expanded statement](lean/Audit.lean), [the model](lean/OddHulls/Cells.lean) and [the normalized objective](lean/OddHulls/Result.lean). Follow the [module map](lean/README.md) through both estimates. The [recorded audit](verification/audit.txt) shows the hypotheses and axioms.
- **For examples**, run `python3 checks/zigzag.py` here. It tests 671 configurations. Run `python3 -B checks/figure.py` to regenerate the [diagram](paper/zigzags.svg) from the same coordinates.

## Credits

Kurz supplied the conjecture, geometric context and zigzag lower-bound idea. The determinant estimate draws on M. Gori and [Pragyaan Gaur](https://arxiv.org/abs/2609.30310v2). The Lean files for slicing and changing coordinates, the determinant definition, and the initial parallelogram calculation in `Fan.lean` adapt Gaur's [Polyhex-Hull](https://github.com/pragyaangaur/Polyhex-Hull/tree/d3fa0287ad18bf435e3b16b779e16cedeca21476). The [MIT notice](lean/OddHulls/LICENSE-Gaur) accompanies that code. The note and formalization were produced with the AI system Astra 6.3 in response to a research request.
