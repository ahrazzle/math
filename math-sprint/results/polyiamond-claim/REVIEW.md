# Review guide

The [source](https://arxiv.org/abs/2612.18485v1) is Sascha Kurz, *Polyominoes with maximum convex hull. A diploma thesis and beyond*, Part II, §II.8. Compare pp. 105 and 108 with the [paper](paper/paper.pdf) and §II.11 problem 2 on p. 123. The source provides the maximum, the family, its enumeration and the verification through 72. The proposed contribution is a finite reduction proving completeness and the related assertions of Theorem 1.

## Human review

1. Compare the class words and family in §2 with the source definition of H and the congruence lemma. A straight row here may have even or odd size. An extra cell on a tree must be a leaf.
2. In §§3–4 trace the classical chain through Proposition L5 for each of the two colors. Lemma 8.8 enters with coefficient one. Inspect the extension to variable segment lengths using Lemmas 8.1, 8.6 and 8.7. All pieces remain attached at designated vertices. Separate convexity of area and the affine bound force equality on each entire ray. Only then can one discard all but a subsequence by scaling. There is no assumption that arbitrary subtrees inherit equality.
3. In §5 check every sign in the six support updates against the sharp corner inequality (Lemma 8.4). This argument explicitly allows overlaps in a formal tree. The two endpoint bounds for the strip argument require that extension. Verify the equalities for dominoes and cherries, including when only a single cell remains. Check the longest path argument when two legs have length one.
4. In §§6–7 check that each filtered simple path corresponds to segments in order, that the two words exhaust a third block, and that runs separated by two or more cells remain separated in the relevant color. The sum of the two color block bounds is 14. If a missing class has no run of length four, at most 21 degree-two cells can miss it. The inequality at n = 85 is strict.
5. In §8 check the reduction at adjacent runs which share an end edge and read the restoration argument in both directions along the row. Test a row of length four, a zero-length arm and a triple containing the optional leaf. The equality of widths in Lemma G2 provides a monotone path containing all edges in that class. The new edge is inserted on this path. The leaf bound at the maximum is Theorem L10 and Lemma G1. The one-below assertion carries its own leaf hypothesis.

## Computational review

* [small.py](checks/small.py) inserts one cell at a time through 11, allowing cycles, with no potential pruning. It also evaluates the two path words using monotone-chain hulls. Compare the outputs with the word table and the [finite base](checks/base.json).
* [enumerate.cpp](checks/enumerate.cpp) generates equality trees through 84. Inspect the three neighbor offsets, the visible-edge gain, the two pendant extensions, the four rotating sets, the prefix encoding with color permutations, and the maximal-row test. The table stores full keys. The program checks equality afresh on each retained tree. The family test traverses disjoint paths because the input graph is a tree. The optional omission tries every leaf. For a quick test compile with `g++ -O3 -std=c++17 checks/enumerate.cpp -o /tmp/iamonds` and run `/tmp/iamonds 18`. Leave assertions enabled.
* [base.py](checks/base.py) compiles and runs the full computation, checks all reported maximum counts against Kurz's formulas with the small exceptions, and checks the one-below range starting at 13. Of the 18,881 qualifying one-below trees, 18,335 are bimonotone and 546 are outside that hypothesis. All are in the family. These numbers count congruence classes summed over sizes 13–84. Code correctness and the proof of completeness of generation are part of the computer-assisted argument. An early cutoff does not suffice.

## Lean scope

The [Lean file](lean/PolyiamondClaim.lean) pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Check [Audit.lean](lean/Audit.lean) and the [root report](../../verification.json). The namespace is `PolyiamondClaim`.

| Declarations | Content | Expected axioms |
| --- | --- | --- |
| transfer, strip_affine, six_step, long_run | Transfer and strip identities, preservation of the gap, numerical forcing inequality | propext, Quot.sound |
| almost_balanced, inherit, double_branch | Implications from numeric hypotheses | propext, Classical.choice, Quot.sound |
| zig_bound, fork_bound | Kernel reduction for 8 and 16 sign masks, using entire supporting edges in integer coordinates | propext, Classical.choice, Quot.sound |

Review the definitions of `supports`, `twiceArea`, `positions` and `step`. The proof does not formalize the support formula for geometric area, the geometric lemmas, the correspondence with trees, the enumeration, or Theorem 1 in full. The root verifier checks the declarations against their recorded dependencies. There is no standalone export or separate kernel replay in that command.
