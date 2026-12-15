# Classifying polyiamonds of maximum convex hull area

[Paper](paper/paper.pdf) · [LaTeX](paper/main.tex) · [Review guide](REVIEW.md) · [Finite base](checks/base.json) · [Lean](lean/PolyiamondClaim.lean)

We propose a computer-assisted proof of [Kurz, Part II, §II.11 problem 2](https://arxiv.org/abs/2612.18485v1), specifically Claim C on p. 105, together with Conjecture A and a strengthening of Conjecture C′ on p. 108. These are research drafts. Priority and independent peer review remain outstanding.

## Results

Measure area in unit triangles. The maximum hull area for a connected figure of n triangles is known to be F(n) = ⌊(n² + 10n + 4)/12⌋. The question is which figures attain it.

* For n ≥ 6 every maximizer consists of a straight row of at least four cells with up to four prescribed arms, possibly with one extra cell. The exact arm words and diagram are in §2.
* For n ≥ 13 the cell tree of every maximizer crosses each lattice line at most once in at least two of the three directions.
* For n ≥ 13 the same family contains every equality tree with at most four leaves whose hull area is one below the maximum. Equality here means that the area meets the tree potential Ψ defined in §2. The extension requires both hypotheses. We do not classify arbitrary figures one unit below the maximum.

The new reduction rules out two short subsequences on paths in equality trees. Beyond 84 cells three alternating strips can be shortened by two cells each, preserving equality and the difference from the maximum. Reversing the move preserves the required structure. The finite base uses exact integer arithmetic. Section 10 gives the resulting counts using Kurz's enumeration of the proposed family.

## Reproduction

Use Python 3.9+ with assertions enabled, g++ with C++17 support, Git, elan, TeX Live with TikZ and Poppler. From this directory run

```sh
(cd lean && lake exe cache get)
(cd ../.. && python3 -B verify.py all --result polyiamond-claim)
```

Require exit status zero and JSON with `ok` true and `mode` equal to `all`. This reruns the finite computations, rebuilds the paper twice, builds Lean and checks the nine axiom reports. To inspect the individual calculations run

```sh
python3 -B checks/small.py
python3 -B checks/base.py
(cd lean && lake build && lake env lean Audit.lean)
```

The full finite base takes about two minutes on the research machine. The checked-in JSON files are reference outputs. Neither program reads them as inputs. See [REVIEW.md](REVIEW.md) for what the checks establish and which arguments still require human review.
