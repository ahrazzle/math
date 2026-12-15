module
public import GroemerDisks.Face

@[expose] public section
noncomputable section
namespace GroemerDisks

set_option maxHeartbeats 1500000
open Real Set

namespace Face
variable (f : Face)

def Equi : Prop := f.x = π/3 ∧ f.y = π/3 ∧ f.z = π/3 ∧ f.a = 2 ∧ f.b = 2 ∧ f.c = 2
def RightIso : Prop := f.x = π/2 ∧ f.y = π/4 ∧ f.z = π/4 ∧ f.a^2 = 8 ∧ f.b = 2 ∧ f.c = 2

private theorem gain {a u : ℝ} (ha : 2 ≤ a) (hu : 0 < cot u) :
    cot u ≤ coeff a * cot u := le_mul_of_one_le_left hu.le (coeff_ge ha)

private theorem tight {a u : ℝ} (ha : 2 ≤ a) (hu : 0 < cot u)
    (ht : coeff a * cot u ≤ cot u) : a = 2 := by
  by_contra h
  exact (not_lt.mpr ht) (lt_mul_of_one_lt_left hu (coeff_strict (lt_of_le_of_ne ha (Ne.symm h))))

theorem capped_large (ha : q ≤ f.a^2/4) :
    √3+β*(f.x-π/3) ≤ f.Q ∧ (f.Q ≤ √3+β*(f.x-π/3) → f.RightIso) := by
  have cx : coeff f.a = q := min_eq_right ha
  have hp := cot_lower f.xpos f.ypos f.hz f.sum β
  have hby := gain f.b2 f.cy
  have hcz := gain f.c2 f.cz
  change _ ≤ q*cot f.x + _ + _ at hp
  have hQ : f.Q = q*cot f.x + coeff f.b*cot f.y + coeff f.c*cot f.z := by rw [Q,cx]
  have ht : √3+β*(f.x-π/3) = 2+β*(f.x-π/2) := by linarith [beta_pi]
  by_cases he : f.x = π/2
  · have hl : √3+β*(f.x-π/3) = (2-β*cos f.x)/sin f.x := by rw [ht,he]; simp
    constructor
    · linarith
    intro hu
    have hb := tight f.b2 f.cy (by linarith)
    have hc := tight f.c2 f.cz (by linarith)
    have hyz : f.y = f.z := by
      by_contra h
      have hl' := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [f.hz,pi_pos])
        f.yacute.le (lt_of_le_of_ne f.yz (Ne.symm h))
      have : f.c < f.b := mul_lt_mul_of_pos_left hl' f.hd
      linarith
    have hcos := f.coslaw
    rw [he,cos_pi_div_two,hb,hc] at hcos
    exact ⟨he,by linarith [f.sum],by linarith [f.sum],by linarith,hb,hc⟩
  have ht' := sharp_tangent (t := β) (by linarith [beta_bounds.1])
    (by linarith [beta_bounds.2]) ⟨f.xpos,f.xpi⟩ he
  exact ⟨by linarith,fun h => by exfalso; linarith⟩

theorem capped_small (ha : q ≤ f.a^2/4) (hz : f.x-π/3 < π/3-f.z) :
    √3 + β*(π/3-f.z) < f.Q := by
  have hp := pi_pos
  have hβ : 0 < 1-β := by linarith [beta_bounds.2]
  have cx : coeff f.a = q := min_eq_right ha
  have hy : π/3 < f.y := by linarith [f.sum]
  have hl := small_control f.hz (by linarith [f.xbig])
  have h0 := cot_lower f.hz f.xpos f.ypos (by linarith [f.sum]) 1
  rw [one_mul] at h0
  have ht := small_angle_margin (u := π/3-f.z) (t := β) (p := π/6)
    (by linarith [pi_gt_d2,beta_pi,rt3_bounds.1])
  have hQ : f.Q = (2-β)*cot f.x + coeff f.b*cot f.y + coeff f.c*cot f.z := by rw [Q,cx,q]
  have hcz := gain f.c2 f.cz
  by_cases h : f.x ≤ π/2
  · have hd : π/6 - (π/3-f.z) ≤ cot f.x := by linarith [cot_ge f.xpos h]
    linarith [gain f.b2 f.cy, mul_le_mul_of_nonneg_left hd hβ.le]
  have hzs : sin f.z ≤ 1/2 := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [f.hz]) (by linarith) (by linarith)
  have hys : √3/2 ≤ sin f.y := by
    rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) f.yacute.le hy.le
  have hr : 4 ≤ f.diam := by linarith [mul_le_mul_of_nonneg_left hzs f.hd.le, f.short]
  have hb : 3 ≤ f.b := by
    unfold b
    linarith [mul_le_mul_of_nonneg_right hr f.sy.le,rt3_bounds.1]
  have cb : coeff f.b = 2-β := min_eq_right (show q ≤ f.b^2/4 by nlinarith [q_bounds.2])
  rw [cb] at hQ
  have hd : π/6-(π/3-f.z) ≤ cot f.x + cot f.y := by
    rw [cot_pair f.hz f.xpos f.ypos (by linarith [f.sum])]
    exact le_trans (by linarith : _ ≤ (0:ℝ)) (div_pos f.sz (mul_pos f.sx f.sy)).le
  linarith [mul_le_mul_of_nonneg_left hd hβ.le]

theorem acute_large (ha : f.a^2/4 < q) :
    √3+β*(f.x-π/3) ≤ f.Q ∧ (f.Q ≤ √3+β*(f.x-π/3) → f.Equi) := by
  have hc : 2*sin f.x ≤ f.Q := by
    rw [f.uncapped ha,area]
    exact mul_le_mul_of_nonneg_right (by nlinarith [f.b2,f.c2]) f.sx.le
  refine ⟨(chord f.xbig (f.acute ha)).trans hc, ?_⟩
  intro ht
  have hx : f.x=π/3 := by
    by_contra h
    linarith [chord_strict (lt_of_le_of_ne f.xbig (Ne.symm h)) (f.acute ha)]
  have hy : f.y=π/3 := by linarith [f.sum,f.xy,f.yz]
  have hz : f.z=π/3 := by linarith [f.sum]
  have hc' : f.c=2 := by
    by_contra h
    have hc2 := lt_of_le_of_ne f.c2 (Ne.symm h)
    have hq : 2*sin f.x < f.Q := by
      rw [f.uncapped ha,area]
      exact mul_lt_mul_of_pos_right (by nlinarith [f.b2]) f.sx
    linarith [chord f.xbig (f.acute ha)]
  unfold c at hc'
  rw [hz] at hc'
  exact ⟨hx,hy,hz,by rw [a,hx,hc'],by rw [b,hy,hc'],by rw [c,hz,hc']⟩

/-- Pay the small angle deviation as the sum of the other two increments. -/
theorem acute_small (ha : f.a^2/4 < q) (hz : f.x-π/3 < π/3-f.z) :
    √3+β*(π/3-f.z) < f.Q := by
  have hy : π/3 < f.y := by linarith [f.sum]
  have hx := hy.trans_le f.xy
  have hh := chord_strict hx (f.acute ha)
  have hh' := chord_strict hy f.yacute
  have hsz : sin f.z ≤ √3/2 := by
    rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos,f.hz])
      (by linarith [pi_pos]) f.zsmall
  have hD : 2 ≤ f.diam*sin f.x := f.a2
  have hl := mul_le_mul_of_nonneg_left f.syz f.hd.le
  have hp : 2*(sin f.y-sin f.z) ≤ f.Q - 2*sin f.x := by
    rw [f.uncapped ha,area]
    have h1 : 2*f.b ≤ f.b*f.c := by nlinarith [f.c2,f.b2]
    have h2 := mul_le_mul_of_nonneg_right h1 f.sx.le
    have h3 := mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr f.syz)
    unfold b at h2 ⊢
    linarith [mul_le_mul_of_nonneg_right f.short f.sx.le]
  linarith [congrArg (β * ·) f.sum]

theorem local_bound :
    √3 + β*f.dev ≤ f.Q ∧ (f.Q ≤ √3 + β*f.dev → f.Equi ∨ f.RightIso) := by
  rcases le_total (π/3-f.z) (f.x-π/3) with h|h
  · rw [dev,max_eq_left h]
    rcases lt_or_ge (f.a^2/4) q with ha|ha
    · exact ⟨(f.acute_large ha).1,fun he => .inl ((f.acute_large ha).2 he)⟩
    exact ⟨(f.capped_large ha).1,fun he => .inr ((f.capped_large ha).2 he)⟩
  rw [dev,max_eq_right h]
  rcases h.eq_or_lt with e|hh
  · rw [← e]
    rcases lt_or_ge (f.a^2/4) q with ha|ha
    · exact ⟨(f.acute_large ha).1,fun he => .inl ((f.acute_large ha).2 he)⟩
    exact ⟨(f.capped_large ha).1,fun he => .inr ((f.capped_large ha).2 he)⟩
  have hq : √3 + β*(π/3-f.z) < f.Q := by
    rcases lt_or_ge (f.a^2/4) q with ha|ha
    · exact f.acute_small ha hh
    exact f.capped_small ha hh
  exact ⟨hq.le, fun he => False.elim (hq.not_ge he)⟩


theorem equality_iff : f.Q = √3 + β*f.dev ↔ f.Equi ∨ f.RightIso := by
  refine ⟨fun h => f.local_bound.2 h.le, ?_⟩
  rintro (⟨hx,hy,hz,ha,hb,hc⟩|⟨hx,hy,hz,_,hb,hc⟩)
  · rw [f.uncapped (by rw [ha]; linarith [q_bounds.1]),area,dev,hx,hz,hb,hc,
      sin_pi_div_three]
    simp only [sub_self, max_self]
    ring
  · have ht : cot (π/4) = 1 := by
      rw [cot_eq_cos_div_sin,cos_pi_div_four,sin_pi_div_four,div_self]
      positivity
    have hv : cot (π/2) = 0 := by simp [cot_eq_cos_div_sin]
    rw [Q,dev,hx,hy,hz,hb,hc,ht,hv,coeff_two,max_eq_left (by linarith [pi_pos])]
    linarith [beta_pi]

/-- Lemma 2, with the maximum written out and both equality directions. -/
theorem triangle_lemma :
    let err := max |f.x-π/3| (max |f.y-π/3| |f.z-π/3|)
    √3 + β*err ≤ f.Q ∧ (f.Q = √3 + β*err ↔ f.Equi ∨ f.RightIso) := by
  dsimp only
  rw [← f.dev_eq]
  exact ⟨f.local_bound.1,f.equality_iff⟩

end Face
end GroemerDisks
end

