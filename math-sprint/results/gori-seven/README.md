# The convex hull of seven equal segments in three and four dimensions

[Paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Lean](lean/GoriSeven.lean) · [Axiom audit](lean/Audit.lean) · [Review guide](REVIEW.md)

**The proposed maximum hull volume for seven connected unit segments is 49 cot(π/7)/(18√3), about 3.2636182876.** A maximizing path rises by 1/√3 at each step and projects onto a regular heptagon. In four dimensions the proposed maximum is 49√7 cot(π/7)/384, about 0.7010520864. Section 13 gives an explicit optimal path. Competitors may branch and may have contacts anywhere along a segment.

This addresses a subcase of [Gori's Conjecture 1.9](https://doi.org/10.68381/jca14005). In dimension three Theorem 1 includes all positive lengths whose geometric mean G and root mean square R satisfy 503 G⁶ ≥ 500 R⁶. In dimension four Theorem 4 in §10 gives the same conclusion for 503 G⁸ ≥ 500 R⁸. Each theorem gives an upper and a lower bound outside that range, with a further test for when they agree. Seven arbitrary lengths and the general conjecture remain unresolved by this draft. The [six-segment comparison](../gori-six/README.md) uses a different argument.

## Try it

Run from this directory.

```sh
python3 -B checks/paths.py 1 1 1 1 1 1 1
python3 -B checks/paths.py 1 1 1 1 1 1 1.05
```

The three-dimensional output gives approximate vertices, weights, a measured volume and the path benchmark. The lengths in the second example satisfy the sufficient condition. The numerical program also works outside the proven range and makes no certification there.

## Reproduce the verification

```sh
python3 -B checks/seven.py
python3 -B checks/seven4.py
python3 -B checks/paths.py
python3 -B checks/unit4.py
(cd lean && lake exe cache get && lake build && lake env lean Audit.lean)
(cd ../.. && python3 -B verify.py all --result gori-seven)
```

Use Python 3.9+ with assertions enabled, g++ with C++17, Git, elan, TeX Live and Poppler. The first two scripts generate and verify the finite comparisons. The next two scripts run numerical checks for the path constructions. The last command compares the JSON summaries, verifies the Lean audit and rebuilds the paper. Expect exit code zero, mode `all` and `ok` true.

This is an AI-generated candidate proof, pending independent mathematical review. Priority is unverified. The Lean theorems cover scalar parts of the proof. See [REVIEW.md](REVIEW.md) for their precise scope.

