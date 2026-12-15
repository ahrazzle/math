# Review guide

## Theorem 1

Read [Gori, Journal of Convex Analysis 14 (2007), pp. 51–53 and proof of Theorem 1.5](https://journalofconvexanalysis.com/articles/jca14005/jca14005.pdf). Theorem 1.5 asks for a signed permutation and isometry for every list of vectors. It allows zero determinants, crucial for repeated directions and zero rows of the Gale matrix. Check the complementary-minor sign after the permutation. Negating odd columns contributes the product of all column signs divided by the two omitted signs. A global orientation reversal is allowed. The zero-rank and intermediate-rank cases are immediate when the rank is below d.

## Theorem 2

Check the trace normalization, the two omitted weight factors in each scaled determinant and the invariance of the norm under reordering weights. The spectral recursion proves simplicity of the positive top eigenvalue of the Hermitian matrix. Its associated real plane has dimension two. Differentiation uses the diagonal of the whole plane projector. The construction reaches equality because the sum with absolute values dominates the signed sum on this plane. Existence of a weight minimizer and the explicit equal-length example require no uniqueness assumption.

[frames.py](checks/frames.py) checks 160 integer matrices in identity-block form, including parallel directions. It tests the two-dimensional kernel sorting by exact rational slopes. It separately starts from weights, builds an orthonormal complement numerically and derives the lengths from that complement. The 45 floating-point checks compare the resulting absolute determinant sums to the predicted values. They do not solve the inverse optimization problem for arbitrary input lengths. The numerical tolerances appear in the code.

[Lean](lean/GoriTwo.lean) proves `positive_minors` given the planar order and the complementary-minor relation after a global orientation choice. The product of all alternating signs is folded into the orientation choice. This Lean theorem is only the final sign multiplication: it takes the sorted order and the dual identity as hypotheses and multiplies two nonnegative numbers. It also proves `optimal_diagonal` given the stationarity and trace identities. Lean does not construct a Gale transform or a path, prove the geometry theorems, or develop the spectral argument. Both audited declarations use only propext, Classical.choice and Quot.sound. Pins and PDF hashes are recorded in the root catalog and verification report.

## Related work

For context see [Joós and Lángi on zonotopes](https://arxiv.org/abs/2206.03204) and [Ivanov on tight frames](https://arxiv.org/abs/1804.10055). The method uses standard complementary minors and spectral analysis. A broader priority check should include equivalent results for zonotopes with prescribed generator lengths, as well as citations to Gori.
