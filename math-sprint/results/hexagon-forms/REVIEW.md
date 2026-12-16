# Reviewing the hexagon correspondence

Compare [Kurz §II.10 and §II.11 problem 5](https://arxiv.org/abs/2612.18485v1) with [the paper](paper/paper.pdf). Kurz proves the numerical identity by a trace formula. The requested object is an explicit matching. It may depend on the choice of a primitive seed. For the broader theory see [Aka, Einsiedler and Wieser](https://arxiv.org/abs/1901.05833), [Aka, Andritsch and Wieser](https://arxiv.org/abs/2606.03472) and [Chua](https://arxiv.org/abs/2407.02523).

## Human review

1. Fix one permissible residue e and one primitive seed. In §§2–3 check the signs of all six minors, including the case in which their first three entries are zero. Verify integrality, the Plücker relation and primitivity. Compare the symmetry subgroup of order six with the full lattice group of order twelve.
2. In §§4–5 check multiplication in the order with basis 1, η, i, iη. The two products give different triples. Factor the conjugate of m on the right. The norm of the gcd divides A because the last three coordinates of m are relatively prime. This avoids assuming gcd(A,B,C) = 1.
3. In §6 verify that one uses determinant +1 for basis changes. A fixed form has exactly twelve ordered frames. Over a fixed target, its automorphism group acts freely and transitively on those frames. In §7 inspect the two applications of the gcd argument and confirm that every common divisor is preserved.
4. In §8 the seed construction needs one diagonal representation, potentially imprimitive. See [Sun, equation (4.4)](https://arxiv.org/abs/0905.0635) for Dickson's result. Check the three simultaneous trials, especially p = 2, and why lifting preserves primitivity at every other prime. The modular condition in the formal theorem is encoded partly by this representation hypothesis.
5. In §9 distinguish the arithmetic identity from geometric feasibility away from the least half-perimeter. The determinant and multiplication operations in [hexagon.py](hexagon.py) are exact. [roundtrip.py](checks/roundtrip.py) independently generates a box of triples, reduced forms and feasible corner cuts. Its committed [reference counts](checks/roundtrip.json) are outputs only.

## Formal statement

The canonical entry is [HexagonForms.lean](lean/HexagonForms.lean). Read the definitions of `Q`, `T`, `right`, `left`, `change`, `Proper`, `Orbit`, `Aut`, `Representatives`, `Side`, `forget`, `weight` and `hurwitz`. [Audit.lean](lean/Audit.lean) expands the numerical identity.

| File in lean/HexagonForms | What to check |
| --- | --- |
| Algebra, Division | Explicit product, norm, Euclidean approximation with total error at most 7/8, minimum norm in a left span |
| Wedge, Plane | Constructing the frame from two triples, uniqueness under proper basis change |
| Frames, Forms | Both directions of the gcd argument, equivalence between unit action and proper substitution |
| Count, Mass | Exactly twelve units, both fiber counts, disjoint union of targets, residue weight |
| Lift | Primitive seed from any representing triple, including even prime factors |
| Content | Common divisors of the target and the form coincide for a primitive seed |
| Reduced | Gauss reduced forms: existence by descent on A, uniqueness from the lower bound on the form, a finite box for the class list |

The theorems `bijection` and `identity` assume one solution of x² + 3y² + 3z² = D and a complete system of proper representatives at −D. `bijection_reduced` and `identity_reduced` take the Gauss reduced forms as that system: `reduced_representatives` in [Reduced.lean](lean/HexagonForms/Reduced.lean), contributed by Shahid Arifuddin, proves they are complete and irredundant, so these two theorems assume only the diagonal solution. The same file records that x² + 3y² + 3z² misses every D ≡ 2 mod 3 and that a representation of 9k reduces to one of k. For the numerical identity the index set is finite. Neither hypothesis presupposes the count. The formal Hurwitz convention uses 2 divided by the order of the proper automorphism group. The conversion to traditional exceptional weights and the application to geometric hexagons are on paper. Lean does not prove Dickson's theorem or verify Python.

## Reproduction for agents

Run the README commands and compare the [root report](../../verification.json) with the [catalog](../../catalog.json). The pins are Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The axiom reports for `HexagonForms.coordinates` and `HexagonForms.no_diag_mod_three` list propext and Quot.sound. The other 27 list propext, Classical.choice and Quot.sound. Stop on an unexpected dependency, omitted name or nonzero exit status. Inspect the statement before interpreting a pass.

The independent replay script runs the eleven submodules in separate processes, then the exact root name through LeanChecker. The single-file export concatenates the local code in dependency order and retains pinned Mathlib imports. After edits regenerate it with `cd lean && python3 -B standalone.py`, then run all checks again. The Python export check scans all canonical modules for proof placeholders and verifies module coverage. Replays and the export are separate from the root verifier.
