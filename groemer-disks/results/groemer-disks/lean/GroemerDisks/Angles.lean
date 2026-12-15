module
public import GroemerDisks.Core
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace GroemerDisks

set_option maxHeartbeats 1500000
open Real Set

def β : ℝ := 6*(2-√3)/π
def q : ℝ := 2-β

theorem rt3_sq : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
theorem rt3_bounds : (1.732 : ℝ) < √3 ∧ (√3 : ℝ) < 1.733 := by
  constructor <;> nlinarith [rt3_sq, Real.sqrt_nonneg (3:ℝ)]
theorem beta_pi : β * π = 6*(2-√3) := div_mul_cancel₀ _ pi_pos.ne'
theorem beta_bounds : 0.5 < β ∧ β < 0.52 := by
  unfold β
  rw [lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
  constructor <;> linarith [pi_gt_d2, pi_lt_d2, rt3_bounds.1, rt3_bounds.2]
theorem q_bounds : 1 < q ∧ q < 2 := by
  unfold q
  constructor <;> linarith [beta_bounds.1, beta_bounds.2]

theorem chord_strict {x : ℝ} (hx : π/3 < x) (hu : x < π/2) :
    √3 + β*(x-π/3) < 2*sin x := by
  have hp := pi_pos
  have h := strictConcaveOn_sin_Icc.secant_strict_mono
    (a := π/3) (x := x) (y := π/2) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩ hx.ne' (by linarith) hu
  rw [sin_pi_div_two, sin_pi_div_three,
    show (1-√3/2)/(π/2-π/3) = β/2 from (div_eq_iff (by linarith : π/2-π/3 ≠ 0)).2
      (by linarith [beta_pi]), lt_div_iff₀ (sub_pos.mpr hx)] at h
  linarith

theorem chord {x : ℝ} (hx : π/3 ≤ x) (hu : x < π/2) :
    √3 + β*(x-π/3) ≤ 2*sin x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, sin_pi_div_three]
    linarith
  exact (chord_strict h hu).le

theorem half_chord {u : ℝ} (hu : 0 < u) (hu' : u < π/3) :
    0.95 * u ≤ 2*sin (u/2) := by
  have h := strictConcaveOn_sin_Icc.secant_strict_mono (a := 0) (x := u/2) (y := π/6)
    ⟨le_rfl,pi_pos.le⟩ ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    (by linarith) (by linarith) (by linarith)
  rw [sin_zero, sin_pi_div_six, sub_zero, sub_zero, sub_zero, sub_zero] at h
  have hr : (0.95:ℝ) < (1/2)/(π/6) := (lt_div_iff₀ (by linarith)).2 (by linarith [pi_lt_d2])
  have := (lt_div_iff₀ (by linarith : 0 < u/2)).mp (hr.trans h)
  linarith

/-- Smallest angle control, using a chord instead of integrating the derivative. -/
theorem small_control {z : ℝ} (hz : 0 < z) (hz' : z < π/3) :
    √3 + (π/3-z)^2 ≤ (2-cos z)/sin z := by
  have hp := pi_pos
  have hs := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have hl := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ z) (by linarith) hz'.le
  rw [sin_pi_div_three] at hl
  have hm : sin z ≤ 0.95^2 := by linarith [rt3_bounds.2]
  have hc := half_chord (u := π/3-z) (by linarith) (by linarith)
  have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 0.95*(π/3-z)) hc 2
  have ht := sin_sq_eq_half_sub ((π/3-z)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cos_sub, sin_pi_div_three, cos_pi_div_three] at ht
  rw [le_div_iff₀ hs]
  linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (π/3-z))]

theorem cot_pair {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x+y+z=π) :
    cot y + cot z = sin x / (sin y * sin z) := by
  have sy := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have sz := sin_pos_of_pos_of_lt_pi hz (by linarith)
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, ← sin_pi_sub x,
    show π-x=y+z by linarith, sin_add]
  field_simp
  ring

/-- Multiply by sin x to avoid half-angle denominators. -/
theorem cot_lower {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x+y+z=π) (t : ℝ) :
    (2-t*cos x)/sin x ≤ (2-t)*cot x + cot y + cot z := by
  have sx := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have sz := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have hl : 2*sin y*sin z ≤ 1+cos x := by
    have hc := cos_le_one (y-z)
    rw [cos_sub] at hc
    have hh := cos_pi_sub x
    rw [show π-x=y+z by linarith,cos_add] at hh
    linarith
  rw [add_assoc,cot_pair hx hy hz hs,cot_eq_cos_div_sin,div_le_iff₀ sx,add_mul,
      mul_assoc, div_mul_cancel₀ _ sx.ne']
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (mul_pos sy sz)]
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (cos_le_one x)), sin_sq_add_cos_sq x]

theorem cot_ge {x : ℝ} (hx : 0 < x) (hx' : x ≤ π/2) :
    π/2 - x ≤ cot x := by
  have h := le_tan (x := π/2-x) (by linarith) (by linarith)
  rwa [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub,← cot_eq_cos_div_sin] at h

end GroemerDisks
end

