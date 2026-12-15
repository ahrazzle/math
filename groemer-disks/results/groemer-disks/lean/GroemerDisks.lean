module
public import GroemerDisks.Minimum
public import GroemerDisks.Examples
public import GroemerDisks.Limit
public import GroemerDisks.Inverse
public import GroemerDisks.Prices
public import GroemerDisks.Sector
public import GroemerDisks.Corner
public import GroemerDisks.Small

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 1000000

/-- Saving one step when two child estimates are joined. -/
theorem join_saving (x y : ℕ) : cap x + cap y ≤ cap (x+y+2) := by
  unfold cap
  nlinarith [Nat.zero_le (x*y), Nat.zero_le x, Nat.zero_le y]

/-- No step can be saved in a tight first peel with positive remaining curvature. -/
theorem tight_peel {m n b r x : ℕ} (hr : 1 ≤ r) (hn : n ≤ b+m)
    (hc : 12*m ≤ cap x) (hs : x+6 ≤ b+r) (ht : cap (b+r-1) < 12*n) :
    x+6=b+r ∧ (1 ≤ x → cap (x-1) < 12*m) := by
  have ha : x+6=b+r := by
    by_contra h
    let y := b+r-7
    have hy : x ≤ y := by unfold y; omega
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hy 3) 2
    have h2 : b+r-1+3=y+3+6 := by unfold y; omega
    have h3 : b ≤ y+6 := by unfold y; omega
    unfold cap at *
    rw [h2] at ht
    nlinarith
  refine ⟨ha, ?_⟩
  intro hx
  rw [← ha] at ht
  unfold cap at *
  have h5 : x+6-1+3=x-1+3+6 := by omega
  rw [h5] at ht
  have h6 : b ≤ x-1+6 := by omega
  nlinarith

/-- Short-angle comparison after the cotangent imbalance estimate. -/
theorem short_angle {u v D : ℝ}
    (hs : v < 0.2 → 0.19+0.25*(2*u-v)^2 ≤ D)
    (hl : 0.2 ≤ v → max 0.19 (0.51*v)+0.40*(2*u-v)^2 ≤ D) :
    0.65*u < D := by
  rcases lt_or_ge v 0.2 with h|h
  · linarith [hs h,sq_nonneg (2*u-v-0.65)]
  have hx := hl h
  have h1 := le_max_left (0.19:ℝ) (0.51*v)
  have h2 := le_max_right (0.19:ℝ) (0.51*v)
  linarith [sq_nonneg (2*u-v-0.40625)]

/-- Combining the positive angle excess with the across-edge contribution. -/
theorem opposite_edge {w D N : ℝ} (hw : 0 ≤ w) (hd : 0.51*w ≤ D)
    (he : π/6 ≤ w → 0.51*w+(w-π/6)^2 ≤ D)
    (hn : min 0.19 (0.65*w) ≤ N) : 0.77*w ≤ D+N := by
  rcases min_choice (0.19:ℝ) (0.65*w) with h|h <;> rw [h] at hn
  · rcases le_total (π/6) w with ht|ht
    · linarith [he ht,pi_lt_d2,sq_nonneg (w-π/6-0.13)]
    linarith [pi_lt_d2]
  linarith

/-- At the inclusive upper endpoint of the parametric density interval. -/
theorem parameter_budget {r a U : ℝ} (hr : 1 ≤ r) (hi : r=1 ∨ 2 ≤ r)
    (ha : a ≤ 3*(2-√3)/2)
    (hs : r=1 → 0.77*π/3 ≤ U)
    (hl : 2 ≤ r → 0.65*π/3+2*(2-√3)*(r-1) ≤ U) :
    a*(r+1) < U := by
  have h3 : 1.732 < √3 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  rcases hi with h|h
  · subst r
    linarith [hs rfl, pi_gt_d2]
  have hu : 0 < 2-√3 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith [hl h,pi_gt_d2,mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ r+1),
    mul_nonneg hu.le (sub_nonneg.mpr h)]

end GroemerDisks
end
