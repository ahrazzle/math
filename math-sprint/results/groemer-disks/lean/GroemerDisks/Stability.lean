module
public import GroemerDisks.Certificate

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Cost of distorting one equilateral triangle. The two ratios correspond
to the base and the altitude when both adjacent sides are initially two. -/

theorem rt2_sq : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
theorem rt2_bounds : (1.414 : ℝ) < √2 ∧ (√2 : ℝ) < 1.415 := by
  constructor <;> nlinarith [rt2_sq,Real.sqrt_nonneg (2:ℝ)]

def κ : ℝ := (2*√2-2)/alpha
theorem kappa_alpha : κ*alpha=2*√2-2 := div_mul_cancel₀ _ alpha_pos.ne'
theorem kappa_gt : 3 < κ := by
  apply lt_of_mul_lt_mul_right _ alpha_pos.le
  rw [kappa_alpha]
  unfold alpha
  linarith [rt2_bounds.1,rt3_bounds.1]

/-- Chord in a quadrant circle with endpoints (1,√3) and (√2,√2). -/
theorem circle_mix {u s t : ℝ} (h : u^2+s^2=4) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : u=1+(√2-1)*t) :
    √3-(√3-√2)*t ≤ s ∧ √3+alpha*t ≤ u*s := by
  have hv : √3-(√3-√2)*t ≤ s := by
    have ha := mul_nonneg (add_nonneg (sq_nonneg (√2-1)) (sq_nonneg (√3-√2)))
      (mul_nonneg ht (sub_nonneg.mpr ht'))
    have he : s^2-(√3-(√3-√2)*t)^2 =
        ((√2-1)^2+(√3-√2)^2)*(t*(1-t)) := by
      rw [hu] at h
      linear_combination h + (t-1)*rt3_sq - 2*t*rt2_sq
    nlinarith
  refine ⟨hv,?_⟩
  have hb : 0 ≤ √2-1 := by linarith [rt2_bounds.1]
  have hc : 0 ≤ √3-√2 := by linarith [rt3_bounds.1,rt2_bounds.2]
  have hd : 0 ≤ u := by rw [hu]; positivity
  have hf := mul_nonneg (mul_nonneg hb hc) (mul_nonneg ht (sub_nonneg.mpr ht'))
  have hm := mul_le_mul_of_nonneg_left hv hd
  rw [hu] at hm ⊢
  unfold alpha
  linarith [congrArg (· * t) rt2_sq]

namespace Face
variable (f : Face)

def baseRatio := 2*sin (f.x/2)
def altRatio := 2*cos (f.x/2)/√3
def extra := f.b+f.c-4

theorem shape_bounds (hh : f.x ≤ π/2) :
    1 ≤ f.baseRatio ∧ f.baseRatio ≤ √2 ∧ 0 ≤ f.altRatio ∧ f.altRatio ≤ 1 := by
  have hl : π/6 ≤ f.x/2 := by linarith [f.xbig]
  have hu : f.x/2 ≤ π/4 := by linarith
  have h1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith [pi_pos]) hl
  have h2 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith [pi_pos]) hu
  have h3 := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos])
    (by linarith [pi_pos]) hl
  have h4 := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_pos] : -(π/2) ≤ f.x/2) (by linarith [pi_pos])
  rw [sin_pi_div_six] at h1
  rw [sin_pi_div_four] at h2
  rw [cos_pi_div_six] at h3
  unfold baseRatio altRatio
  exact ⟨by linarith,by linarith,by positivity,(div_le_iff₀ (by positivity : 0 < √3)).mpr
    (by linarith)⟩

theorem shape_cost (hh : f.x ≤ π/2) :
    0 ≤ f.extra ∧ 0 ≤ f.area-√3 ∧
    2*(f.baseRatio-1)+f.extra ≤ κ*(f.area-√3) ∧
    2*(1-f.altRatio)+f.extra ≤ 10/7*(f.area-√3) := by
  obtain ⟨hl,hu,_,_⟩ := f.shape_bounds hh
  let t := (f.baseRatio-1)/(√2-1)
  have hr : 0 < √2-1 := by linarith [rt2_bounds.1]
  have ht : 0 ≤ t := div_nonneg (by linarith) hr.le
  have ht' : t ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
  have ht0 : f.baseRatio=1+(√2-1)*t := by
    rw [show (√2-1)*t=f.baseRatio-1 from mul_div_cancel₀ _ hr.ne']
    ring
  have hcos := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_pos,f.xpos] : -(π/2) ≤ f.x/2) (by linarith [pi_pos])
  have hsum : f.baseRatio^2+(2*cos (f.x/2))^2=4 := by
    unfold baseRatio
    linarith [sin_sq_add_cos_sq (f.x/2)]
  obtain ⟨h0,h1⟩ := circle_mix hsum (by positivity) ht ht' ht0
  have hex : 0 ≤ f.extra := by unfold extra; linarith [f.b2,f.c2]
  have hs : 0.8 ≤ sin f.x := by
    have h := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hh f.xbig
    rw [sin_pi_div_three] at h
    linarith [rt3_bounds.1]
  have hc : √3 + alpha*t + 0.8*f.extra ≤ f.area := by
    have hprod : 4+2*f.extra ≤ f.b*f.c := by unfold extra; nlinarith [f.c2,f.b2]
    have hsin : f.baseRatio*(2*cos (f.x/2))=2*sin f.x := by
      unfold baseRatio
      linarith [sin_two_mul (f.x/2),show sin (2*(f.x/2))=sin f.x by congr 1; ring]
    rw [hsin] at h1
    unfold area
    linarith [mul_le_mul_of_nonneg_right hprod f.sx.le,mul_le_mul_of_nonneg_right hs hex]
  have he : 2*(1-f.altRatio) ≤ 10/7*alpha*t := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<√3)
    have ha : √3*f.altRatio=2*cos (f.x/2) := mul_div_cancel₀ _ (by positivity)
    have hb : 2*(√3-√2) ≤ 10/7*√3*alpha := by
      unfold alpha
      linarith [rt2_bounds.1,rt3_bounds.1,rt3_sq]
    linarith [mul_le_mul_of_nonneg_right hb ht]
  refine ⟨hex,by linarith [mul_nonneg alpha_pos.le ht],?_,by linarith⟩
  have hk := kappa_gt
  linarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ κ),
    congrArg (· * t) kappa_alpha, mul_le_mul_of_nonneg_right hk.le hex]

/-- Local length comparison for corresponding chords via the isosceles
intermediate triangle. Lengths and ratios are real scalars. -/
theorem chord_cost (hh : f.x ≤ π/2) {l mid actual : ℝ} (hl : l ≤ 2)
    (hx : mid ≤ f.baseRatio*l) (hy : f.altRatio*l ≤ mid)
    (he : |actual-mid| ≤ f.extra) :
    actual-l ≤ κ*(f.area-√3) ∧ l-actual ≤ 10/7*(f.area-√3) := by
  obtain ⟨h1,_,_,h2⟩ := f.shape_bounds hh
  obtain ⟨_,_,h3,h4⟩ := f.shape_cost hh
  rw [abs_le] at he
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h1)]
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h2)]

end Face

theorem contact_cutoff {δ a b : ℝ} (h : δ < alpha)
    (h1 : a-b ≤ κ*δ) (h2 : b-a ≤ 10/7*δ) (hb : b=2 ∨ 2*√3 ≤ b) :
    a < 2*√2 ↔ b=2 := by
  constructor
  · intro ha
    rcases hb with he|he
    · exact he
    unfold alpha at h
    linarith [rt3_bounds.1,rt2_bounds.2]
  intro he
  linarith [mul_lt_mul_of_pos_left h (by linarith [kappa_gt] : 0 < κ),kappa_alpha]

end GroemerDisks
end

