module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Quantitative steps of the disk hull argument. The geometric construction of
the data is external. The indices of Layers are count, perimeter allowance and
total positive curvature. A join encodes siblings with the correction of three. -/
@[expose] public section
namespace GroemerDisks

set_option maxHeartbeats 900000
open Real Set

def cap (x : ℕ) := (x+3)^2+3

theorem join_count (x y : ℕ) : cap x + cap y ≤ cap (x+y+3) := by
  unfold cap
  nlinarith [Nat.zero_le (x*y), Nat.zero_le x, Nat.zero_le y]

theorem peel_count {m s b x k : ℕ} (h : 12*m ≤ cap x)
    (hs : s ≤ b) (hp : x+6 ≤ b+k) : 12*(s+m) ≤ cap (b+k) := by
  have ht := Nat.pow_le_pow_left (show x+3+6 ≤ b+k+3 by omega) 2
  unfold cap at *
  nlinarith

inductive Layers : ℕ → ℕ → ℕ → Prop where
  | point : Layers 1 0 0
  | outside (s b : ℕ) (h : s ≤ b) : Layers s b 0
  | join {n m b c r t : ℕ} : Layers n b r → Layers m c t →
      Layers (n+m) (b+c+3) (r+t)
  | peel {m s b c k r : ℕ} : Layers m c r → s ≤ b → c+6 ≤ b+k →
      Layers (s+m) b (k+r)

theorem isoperimetric {n b r : ℕ} (h : Layers n b r) : 12*n ≤ cap (b+r) := by
  induction h with
  | point => decide
  | outside s b hs =>
    unfold cap
    have sq : 6*b ≤ b^2+9 := by
      have H : 0 ≤ ((b : ℤ)-3)^2 := sq_nonneg _
      have : 6*(b : ℤ) ≤ (b : ℤ)^2+9 := by nlinarith
      exact_mod_cast this
    nlinarith
  | @join n m b c r t _ _ ih jh =>
    rw [show b+c+3+(r+t)=b+r+(c+t)+3 by omega, Nat.mul_add]
    exact (Nat.add_le_add ih jh).trans (join_count _ _)
  | peel _ hs hp ih => exact peel_count ih hs (by omega)

/-- List of (signed interior curvature, sum of normalized crossing errors).
Each crossing face is used at most once in the paper construction. -/
def budget (data : List (ℤ × ℝ)) : ℝ := (data.map Prod.snd).sum
def charge (data : List (ℤ × ℝ)) : ℕ := (data.map (fun p => p.1.toNat)).sum

theorem curvature_cost (data : List (ℤ × ℝ))
    (h : ∀ p ∈ data, |(p.1 : ℝ)| ≤ p.2) : (charge data : ℝ) ≤ budget data := by
  induction data with
  | nil => simp [charge, budget]
  | cons p l ih =>
    have h1 := h p (List.mem_cons_self ..)
    have h2 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have ht : (p.1.toNat : ℝ) ≤ |(p.1 : ℝ)| := by
      rcases le_total 0 p.1 with hp | hp
      · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hp]
        exact le_abs_self _
      · rw [Int.toNat_eq_zero.mpr hp, Nat.cast_zero]
        exact abs_nonneg _
    simpa [budget, charge] using add_le_add (ht.trans h1) h2

/-- Integer alternatives for any E at most L+1. The first branch is the square
case excluded geometrically. The second requires a flat development. -/
theorem last_step {n b L : ℕ} {E : ℝ} (data : List (ℤ × ℝ))
    (h : Layers n b (charge data)) (hl : (L+2)^2+3 < 12*n)
    (hc : ∀ p ∈ data, |(p.1 : ℝ)| ≤ p.2)
    (he : b + 2 * budget data ≤ E) (hu : E ≤ L+1) :
    (b+1=L ∧ charge data=1 ∧ E=L+1 ∧ budget data=1) ∨
    (b=L ∧ charge data=0 ∧ 2*budget data ≤ 1) ∨
    (b=L+1 ∧ charge data=0 ∧ E=L+1 ∧ budget data=0) := by
  have h0 := isoperimetric h
  unfold cap at h0
  have hlo : L ≤ b + charge data := by
    by_contra! hf
    have := Nat.pow_le_pow_left (show b+charge data+3 ≤ L+2 by omega) 2
    omega
  have hcost := curvature_cost data hc
  have hhi : b + 2*charge data ≤ L+1 := by
    have : (b : ℝ) + 2*(charge data : ℝ) ≤ (L : ℝ)+1 := by linarith
    exact_mod_cast this
  rcases lt_trichotomy b L with h1 | h1 | h1
  · have hb : b+1=L := by omega
    have hr : charge data = 1 := by omega
    have hb' : (b : ℝ)+1 = L := by exact_mod_cast hb
    rw [hr, Nat.cast_one] at hcost
    exact .inl ⟨hb,hr,by linarith,by linarith⟩
  · exact .inr (.inl ⟨h1,by omega,by subst b; linarith⟩)
  · have hb : b=L+1 := by omega
    have hr : charge data = 0 := by omega
    have hb' : (b : ℝ) = L+1 := by exact_mod_cast hb
    rw [hr, Nat.cast_zero] at hcost
    exact .inr (.inr ⟨hb,hr,by linarith,by linarith⟩)


noncomputable def tangentGap (t x : ℝ) := (2-t*cos x)/sin x - (2+t*(x-π/2))

private theorem slope {t x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt (tangentGap t) ((t*cos x^2-2*cos x)/sin x^2) x := by
  have hs := sin_pos_of_mem_Ioo hx
  have h1 := ((hasDerivAt_cos x).const_mul t).const_sub 2
  have h2 := (((hasDerivAt_id' x).sub_const (π/2)).const_mul t).const_add 2
  refine ((h1.div (hasDerivAt_sin x) hs.ne').sub h2).congr_deriv ?_
  change ((-(t * -sin x) * sin x - (2-t*cos x)*cos x)/sin x^2 - t*1) = _
  rw [sub_eq_iff_eq_add, div_add' _ _ _ (pow_ne_zero 2 hs.ne')]
  congr 1
  ring

private theorem secant {t a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π) :
    ∃ x ∈ Ioo a b, (t*cos x^2-2*cos x)/sin x^2 =
      (tangentGap t b - tangentGap t a)/(b-a) := by
  refine exists_hasDerivAt_eq_slope (tangentGap t) _ hab ?_ ?_
  · intro x hx
    exact (slope (t := t) (x := x) ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩).continuousAt.continuousWithinAt
  · intro x hx
    exact slope ⟨ha.trans hx.1, hx.2.trans hb⟩

/-- The sharp tangent inequality for the capped cotangent sum, off equality. -/
theorem sharp_tangent {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x ∈ Ioo 0 π) (hne : x ≠ π/2) :
    2+t*(x-π/2) < (2-t*cos x)/sin x := by
  have hz : tangentGap t (π/2) = 0 := by simp [tangentGap]
  apply sub_pos.mp
  change 0 < tangentGap t x
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨y,hy,hs⟩ := secant (t := t) hx.1 h (half_lt_self pi_pos)
    have cy : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [hx.1,hy.1,pi_pos],hy.2⟩
    have sy := sin_pos_of_pos_of_lt_pi (hx.1.trans hy.1) (hy.2.trans (half_lt_self pi_pos))
    have hn : t*cos y^2-2*cos y < 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg (cos y)), cos_le_one y]
    have hq := div_neg_of_neg_of_pos hn (pow_pos sy 2)
    rw [hs, div_lt_iff₀ (sub_pos.mpr h)] at hq
    linarith
  · obtain ⟨y,hy,hs⟩ := secant (t := t) pi_div_two_pos h hx.2
    have cy := cos_neg_of_pi_div_two_lt_of_lt hy.1 (by linarith [hy.2,hx.2,pi_pos])
    have sy := sin_pos_of_pos_of_lt_pi (pi_div_two_pos.trans hy.1) (hy.2.trans hx.2)
    have hn : 0 < t*cos y^2-2*cos y := by nlinarith [mul_nonneg ht (sq_nonneg (cos y))]
    have hq := div_pos hn (pow_pos sy 2)
    rw [hs, div_pos_iff_of_pos_right (sub_pos.mpr h)] at hq
    linarith

theorem small_angle_margin {u t p : ℝ} (hp : 1/4 < p*(1-t)) :
    t*u < u^2 + (1-t)*(p-u) := by nlinarith [sq_nonneg (u-1/2)]

/-- Units are 60 degrees. In the interior take j=0, and count outer gaps otherwise. -/
theorem angle_count {j m : ℕ} (h : 2*m + 6*j ≤ 13)
    (h' : j = 0 → 11 ≤ 2*m) :
    (j = 0 → m = 6) ∧ (1 ≤ j → m ≤ 3) ∧ (2 ≤ j → m = 0) := by omega

end GroemerDisks

