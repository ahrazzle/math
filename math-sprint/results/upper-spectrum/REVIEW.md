# Reviewing the upper spectrum

The shifted target is T = m + 9(n+2). Balanced product maximality uses Kurz's maximum-volume theorem. Conjecture 3 has a qualitative reference to values close to the maximum. The first claim specifies a numerical interval containing the top range discussed on page 65. The second starts at the exact U(n) defined by Kurz.

## Geometry

Verify the cyclic determinant table in Section 1 and the three coordinate projections in Section 2. In the staircase construction k = 0 selects height c−1. The other k select lower heights. At t = 0 or b, a pyramid degenerates and the continuous limit applies. The extra point adds sixfold volume ba−t. This is the source of the adjustable residue.

## Arithmetic

The Lean definition `Gap` lists three allowed losses, realized on paper by coordinate arms, the cyclic tree, and the staircase. `UpperSpectrum.top_interval` proves the balanced-parameter assertion for every n ≥ 9. `UpperSpectrum.fixed_interval` proves the band of Lemma 4 for B ≥ 6 including the two special top gaps. It permits any fitting K with K² ≥ S−1. The proof chooses the first product above the target and constructs staircase parameters by Euclidean division.

`UpperSpectrum.upper_cover` proves the arithmetic of the second claim for every n ≥ 143. Each T from U(n)+9(n+2) to the balanced product ⌊(n+8)/3⌋⌊(n+9)/3⌋⌊(n+10)/3⌋ has parameters. `finite_cover` and `asymptotic_cover` restate it for 143 ≤ n ≤ 511 and n ≥ 512. The proof is in [FiniteCover.lean](lean/UpperSpectrum/FiniteCover.lean), which imports only `Init`. Its 68 theorems use no axioms. It restates `Gap`, `HasParameters` and the band lemma over natural numbers. If four consecutive even moduli all miss T, their product is at most 48(T+2). The top blocks of one band are filled individually. One certificate for each class n = r+24t, 143 ≤ r ≤ 166, has entries polynomial in t. The kernel checks its identities and coefficientwise inequalities, which covers every t at once. This replaces the combination of moduli, the estimates for n ≥ 512 and the finite computation. `cover_gap` and `cover_parameters` carry the result to the integer definitions. `cover_band` shows that each balanced band in the certificates is an instance of `fixed_interval`, and `cover_top` recovers the conclusion of `top_interval`. These transfer lemmas use the three standard axioms, like the rest of `UpperSpectrum.lean`.

The formal results concern integer parameters. Geometric realization and the identification of the balanced product with M(n)+9(n+2) by Kurz's maximum-volume theorem remain on paper. Axiom output is checked by the verifier.

## Computational dependence

The paper uses the finite computation in `checks/cover.py` for 144 ≤ n ≤ 511. Each partition has a constant set of active bands. When the even moduli have a sufficiently large least common multiple, a missed target would give a positive multiple below that least common multiple. Otherwise only the two residual progressions of the first band are tested. The reported 436,986,638 pairs are covered collectively. Only 8,211 individual residue tests were needed. The Lean proof does not use this computation. The script remains an independent check of the paper's procedure.

The separate witness tests use signed pyramids over supporting planes of the lower-corner hull and the coordinate projection identity. They exercise 3,990 staircase instances, 395 cyclic instances and 428 calls to the witness generator. These checks test the formulas on examples. They are independent of the finite interval argument.
