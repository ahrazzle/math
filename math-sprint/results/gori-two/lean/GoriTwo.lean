module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace GoriTwo

/-- Final sign step for Gale rows `(x i, y i)` in sorted order.
The order is assumed as `y i * x j ≤ y j * x i` for `i < j`, i.e. `det(g_i, g_j) ≥ 0`
(zero rows allowed), together with the dual identity for the minors with `c ≥ 0`;
the conclusion multiplies these two nonnegative numbers. -/
theorem positive_minors {n : ℕ} (x y : Fin n → ℝ) (c : ℝ)
    (hc : 0 ≤ c)
    (order : ∀ i j, i < j → y i * x j ≤ y j * x i)
    (minor : Fin n → Fin n → ℝ)
    (dual : ∀ i j, i < j →
      minor i j = (-1:ℝ)^(i.val+j.val)*c*(x i*y j-x j*y i)) :
    ∀ i j, i < j → 0 ≤ (-1:ℝ)^(i.val+j.val)*minor i j := by
  intro i j hij
  have hs : 0 ≤ x i*y j-x j*y i := by linarith [order i j hij]
  rw [dual i j hij]
  have h : ((-1:ℝ)^(i.val+j.val))^2 = 1 := by
    rw [← pow_mul, mul_comm (i.val+j.val), pow_mul]
    norm_num
  calc
    _ ≤ c*(x i*y j-x j*y i) := mul_nonneg hc hs
    _ = ((-1:ℝ)^(i.val+j.val))^2*(c*(x i*y j-x j*y i)) := by rw [h,one_mul]
    _ = _ := by ring

/-- Stationarity and the two trace identities force the target diagonal. -/
theorem optimal_diagonal {d : ℕ} (w L P : Fin (d+2) → ℝ) (mu : ℝ)
    (hd : 0 < (d:ℝ))
    (trace : ∑ i, P i = 2) (energy : ∑ i, w i * L i ^ 2 = (d:ℝ))
    (crit : ∀ i, 1-P i = mu * (w i * L i ^ 2)) :
    ∀ i, 1-P i = w i * L i ^ 2 := by
  have he : ∑ i, (1-P i) = mu * ∑ i, w i * L i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => crit i
  rw [Finset.sum_sub_distrib,trace,energy] at he
  simp at he
  have hmu : mu = 1 := by
    apply mul_right_cancel₀ (ne_of_gt hd)
    linarith
  intro i
  rw [crit i,hmu,one_mul]

end GoriTwo
