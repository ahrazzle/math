module
public import GroemerDisks
@[expose] public section

open Real
noncomputable section
namespace GroemerDisks.Radial
set_option maxHeartbeats 3000000

def shift (x : ℝ) := min (x-2) 0.63
def credit (x : ℝ) := 0.57 * shift x

theorem bounds {x : ℝ} (hx : 2 ≤ x) : 0 ≤ shift x ∧ shift x ≤ 0.63 :=
  ⟨le_min (by linarith) (by norm_num),min_le_right _ _⟩

private theorem root {x : ℝ} (h : 2 ≤ x) : 1+0.23*shift x ≤ √(x/2) := by
  obtain ⟨hl,hu⟩ := bounds h
  have hh : shift x ≤ x-2 := min_le_left _ _
  have ht : (1+0.23*shift x)^2 ≤ x/2 := by
    linarith [mul_le_mul_of_nonneg_left hu hl]
  nlinarith [sq_sqrt (show 0 ≤ x/2 by linarith),sqrt_nonneg (x/2)]

theorem projected {x y l J : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hl : 2 ≤ l)
    (hj : 0 < J) (ha : J < π/2) (he : l^2=x^2+y^2-2*x*y*cos J) :
    (2+0.46*(shift x+shift y))*(2*sin (J/2)) ≤ l := by
  have hp := pi_pos
  have hu := (bounds hx).1
  have hv := (bounds hy).1
  have hb := mul_le_mul (root hx) (root hy) (by linarith) (sqrt_nonneg _)
  have hh : 2+0.46*(shift x+shift y) ≤ 2*√(x/2)*√(y/2) := by
    linarith [mul_nonneg hu hv]
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < J/2 by linarith) (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*sin (J/2) by linarith))
  have hm : (2*√(x/2)*√(y/2)*(2*sin (J/2)))^2 ≤ l^2 := by
    simp only [mul_pow,sq_sqrt (show 0 ≤ x/2 by linarith),sq_sqrt (show 0 ≤ y/2 by linarith),
      sin_sq_eq_half_sub,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    nlinarith [sq_nonneg (x-y)]
  by_contra! hn
  nlinarith

theorem rising {J : ℝ} (hj : π/3 ≤ J) (ha : J < π/2) :
    1.58*(J-π/3) ≤ 4*sin (J/2)-2 := by
  have hp := pi_pos
  rcases hj.eq_or_lt with h|h
  · rw [← h,show π/3/2=π/6 by ring,sin_pi_div_six]
    linarith
  have ht := strictConcaveOn_sin_Icc.secant_strict_mono (a:=π/6) (x:=J/2) (y:=π/4)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    (by linarith) (by linarith) (by linarith)
  rw [sin_pi_div_four,sin_pi_div_six] at ht
  have hr : (0.79:ℝ) < (√2/2-1/2)/(π/4-π/6) :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith [rt2_bounds.1,pi_lt_d4])
  linarith [(lt_div_iff₀ (by linarith : 0 < J/2-π/6)).mp (hr.trans ht)]

theorem falling {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.25) :
    1-0.90*d ≤ 2*sin ((π/3-d)/2) := by
  rw [show (π/3-d)/2=π/6-d/2 by ring,sin_sub,sin_pi_div_six,cos_pi_div_six]
  have hs := sin_le (show 0 ≤ d/2 by linarith)
  linarith [one_sub_sq_div_two_le_cos (x:=d/2),
    mul_le_mul_of_nonneg_left hs (sqrt_nonneg 3),
    mul_le_mul_of_nonneg_right rt3_bounds.2.le hd,
    mul_le_mul_of_nonneg_right hu hd]

/-- Actual cap-q cost and the exposed edge. J need not be largest.
The sides x,y,l of the given triangle are supplied in the chosen order
via their separation, cosine law and the minimum-angle comparison. -/
theorem exposed (f : Face) {x y l J : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hl : 2 ≤ l)
    (hj : f.z ≤ J) (ha : J < π/2) (he : l^2=x^2+y^2-2*x*y*cos J) :
    f.Q-√3+critical*(l-2) ≥ 1.95*(J-π/3)+credit x+credit y := by
  obtain ⟨h1,h2⟩ := bounds hx
  obtain ⟨h3,h4⟩ := bounds hy
  have hs := projected hx hy hl (f.hz.trans_le hj) ha he
  have hr : 1.25 ≤ critical := by unfold critical;linarith [rt3_bounds.1]
  have hp := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hl)
  have hq := f.twice_price.1
  have hb : 0.51 < β := by
    have hu : (√3 : ℝ) < 1.7321 := by nlinarith [rt3_sq,rt3_bounds.1]
    unfold β;rw [lt_div_iff₀ pi_pos];linarith [hu,pi_lt_d4]
  have hn := mul_nonneg (show 0 ≤ β by linarith) (sub_nonneg.mpr f.zsmall)
  unfold credit
  rcases le_total (π/3) J with hv|hv
  · have hu := rising hv ha
    have hd : 0 ≤ 2*sin (J/2)-1 := by linarith
    linarith [mul_nonneg (add_nonneg h1 h3) hd]
  have hz := mul_le_mul_of_nonneg_left (show π/3-J ≤ π/3-f.z by linarith)
    (show 0 ≤ β by linarith)
  have hv' := mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr hv)
  rcases le_total 0.25 (π/3-J) with ht|ht
  · linarith
  have hh := falling (sub_nonneg.mpr hv) ht
  rw [sub_sub_cancel] at hh
  have ht' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2+0.46*(shift x+shift y) by linarith)
  have hu := mul_le_mul_of_nonneg_right
    (show 2+0.46*(shift x+shift y) ≤ 2.63 by linarith) (sub_nonneg.mpr hv)
  linarith

theorem chord_balance {J excess H : ℝ} (hh : H ≤ 0.7182) (hn : 0 ≤ excess)
    (ht : π/2 ≤ J → alpha+(J-π/2)^2+0.51*(J-π/2) ≤ excess) :
    1.95*(J-π/3)+H ≤ excess+2 := by
  rcases le_total J (π/2) with h|h
  · linarith [pi_lt_d2]
  have he := ht h
  unfold alpha at he
  linarith [sq_nonneg (J-π/2-0.72),rt3_bounds.2,pi_lt_d2]

theorem obstruction {U b L k r : ℝ} (hk : 1 ≤ k) (hr : k ≤ r)
    (hb : L ≤ b+r) (hu : 1.95*(π/3)*k + 4*alpha*(r-k) ≤ U) :
    L+1 < b+U := by
  have ha : 1 < 4*alpha := by unfold alpha;linarith [rt3_bounds.2]
  linarith [mul_le_mul_of_nonneg_right ha.le (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_right pi_gt_d2.le (show 0 ≤ k by linarith)]

end GroemerDisks.Radial
end
#print axioms GroemerDisks.Radial.bounds
#print axioms GroemerDisks.Radial.projected
#print axioms GroemerDisks.Radial.rising
#print axioms GroemerDisks.Radial.falling
#print axioms GroemerDisks.Radial.exposed
#print axioms GroemerDisks.Radial.chord_balance
#print axioms GroemerDisks.Radial.obstruction
