module
public import GroemerDisks.Window

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 3000000

/-! A sharp double charge for the smallest angle. The comparison
triangle has equal base angles z and longest angle π-2z. -/

private theorem angle_product (x y z : ℝ) (hs : x+y+z=π) :
    sin x*sin y - sin (2*z)*sin z = sin (y-z)*sin (y+2*z) := by
  have ht (a b : ℝ) : 2*(sin a*sin b)=cos (a-b)-cos (a+b) := by
    rw [cos_sub,cos_add]; ring
  rw [show x=π-(y+z) by linarith,sin_pi_sub]
  have h := ht (y+z) y
  have h' := ht (2*z) z
  have h'' := ht (y-z) (y+2*z)
  rw [show y+z-y=z by ring,show y+z+y=2*y+z by ring] at h
  rw [show 2*z-z=z by ring,show 2*z+z=3*z by ring] at h'
  rw [show y-z-(y+2*z)=-(3*z) by ring, cos_neg,
    show y-z+(y+2*z)=2*y+z by ring] at h''
  linarith

private theorem angle_mix (x y z : ℝ) (hs : x+y+z=π)
    (sx : 0 < sin x) (_sy : 0 < sin y) (sz : 0 < sin z)
    (st : 0 < sin (2*z)) :
    q*cot x+(sin y)^2/(sin z)^2*cot y+cot z -
      (q*cot (π-2*z)+2*cot z) =
    sin (y-z)*(q*sin z^2-cos x*sin x*sin (2*z))/(sin z^2*sin x*sin (2*z)) := by
  have h1 : cos x*sin (2*z) + sin x*cos (2*z) = sin (y-z) := by
    rw [add_comm,← sin_add,show x+2*z=π-(y-z) by linarith,sin_pi_sub]
  have h2 : sin y*cos y-sin z*cos z= -cos x*sin (y-z) := by
    rw [show x=π-(y+z) by linarith,cos_pi_sub,cos_add,sin_sub]
    linear_combination -(sin y*cos y) * sin_sq_add_cos_sq z +
      (sin z*cos z) * sin_sq_add_cos_sq y
  simp only [cot_eq_cos_div_sin,cos_pi_sub,sin_pi_sub]
  field_simp
  linear_combination q*sin z^2*h1 + sin x*sin (2*z)*h2

private theorem double_cap {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x+y+z=π) (hl : z ≤ π/3) :
    √3+2*β*(π/3-z) < q*cot x + q*cot y + cot z := by
  have hp := pi_pos
  have sz := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have cz := cos_pos_of_mem_Ioo (x:=z) ⟨by linarith,by linarith⟩
  have h1 : z ≤ cot x + cot y := by
    have h := cot_lower hz hx hy (by linarith) 2
    norm_num at h
    have hm := le_tan (x:=z/2) (by linarith) (by linarith)
    rw [tan_eq_sin_div_cos,le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)] at hm
    have he : z*sin z ≤ 2-2*cos z := by
      have h2 := mul_le_mul_of_nonneg_right hm
        (sin_pos_of_pos_of_lt_pi (show 0 < z/2 by linarith) (by linarith)).le
      have h3 := sin_sq_eq_half_sub (z/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h3
      rw [show sin z = 2*sin (z/2)*cos (z/2) by rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
      linarith
    exact le_trans ((le_div_iff₀ sz).mpr he) h
  have h2 : 1/z-z/2 ≤ cot z := by
    rw [cot_eq_cos_div_sin]
    have ht := div_le_div_of_nonneg_left cz.le sz (sin_le hz.le)
    refine le_trans ?_ ht
    field_simp
    nlinarith [one_sub_sq_div_two_le_cos (x:=z)]
  have h3 : 2.81 < 1/z+2*z := by
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hz]
    nlinarith [sq_nonneg (z-0.7025)]
  have h4 := mul_le_mul_of_nonneg_left h1 (by linarith [q_bounds.1] : 0 ≤ q)
  unfold q at *
  linarith [rt3_bounds.1,beta_pi,mul_lt_mul_of_pos_right beta_bounds.1 hz]

namespace Face
variable (f : Face)
private theorem sin_lower : sin f.z^2*f.diam^2 ≥ 4 := by
  have h := f.short
  nlinarith [sq_nonneg (f.diam*sin f.z-2)]

private theorem single_cmp (h : f.b^2/4 < q) :
    sin f.y^2 < q*sin f.z^2 := by
  apply lt_of_mul_lt_mul_right _ (sq_nonneg f.diam)
  unfold b at h
  linarith [mul_le_mul_of_nonneg_left f.sin_lower (by linarith [q_bounds.1] : 0 ≤ q)]

private theorem small_acute (h : f.a^2/4 < q) :
    √3+2*β*(π/3-f.z) ≤ f.Q ∧ (f.Q ≤ √3+2*β*(π/3-f.z) → f.Equi) := by
  have hp := pi_pos
  have hu := f.acute h
  have hs : √3/2 ≤ sin f.x := by
    rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu.le f.xbig
  have hx : sin f.x^2 < q*sin f.z^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg f.diam)
    unfold a at h
    linarith [mul_le_mul_of_nonneg_left f.sin_lower (by linarith [q_bounds.1] : 0 ≤ q)]
  have hz : π/4 < f.z := by
    by_contra! hle
    have hq : q < 1.5 := by unfold q; linarith [beta_bounds.1]
    have hl := sin_le_sin_of_le_of_le_pi_div_two (by linarith [f.hz] : -(π/2) ≤ f.z)
      (by linarith) hle
    rw [sin_pi_div_four] at hl
    have hz2 : sin f.z^2 ≤ 0.5 := by nlinarith [f.sz,rt2_sq]
    have hm := mul_le_mul_of_nonneg_left hz2 (by linarith [q_bounds.1] : 0 ≤ q)
    nlinarith [rt3_bounds.1,rt3_sq]
  have h2 : 2*sin (π-2*f.z) ≤ f.Q := by
    rw [f.uncapped h,area,sin_pi_sub]
    apply le_of_mul_le_mul_right _ f.sz
    have hn := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ f.y-f.z by linarith [f.yz])
      (by linarith [f.sum,f.xpos,f.hz])
    have hn' := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ f.y+2*f.z by linarith [f.hz,f.ypos])
      (by linarith [f.sum,f.xy,f.yz])
    have h3 := angle_product _ _ _ f.sum
    have h4 := mul_nonneg hn hn'
    have h5 := mul_le_mul_of_nonneg_right f.sin_lower (mul_pos f.sx f.sy).le
    unfold b c
    linarith
  have hm := chord (x:=π-2*f.z) (by linarith [f.zsmall]) (by linarith)
  refine ⟨by linarith,fun he => ?_⟩
  have hz' : f.z=π/3 := by
    by_contra hn
    linarith [chord_strict (x:=π-2*f.z) (by linarith [lt_of_le_of_ne f.zsmall hn]) (by linarith)]
  apply (f.acute_large h).2
  rw [hz'] at he
  rw [show f.x=π/3 by linarith [f.sum,f.xy,f.yz]]
  linarith

private theorem bracket (h : f.b^2/4 < q) :
    0 < q*sin f.z^2-cos f.x*sin f.x*sin (2*f.z) := by
  have hp := pi_pos
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < 2*f.z by linarith [f.hz])
    (by linarith [f.zsmall])
  have ht := f.single_cmp h
  rcases le_or_gt (π/2) f.x with hu|hu
  · have hn := cos_nonpos_of_pi_div_two_le_of_le hu (by linarith [f.xpi])
    have h1 := mul_nonpos_of_nonpos_of_nonneg hn f.sx.le
    linarith [sq_nonneg (sin f.y),mul_nonpos_of_nonpos_of_nonneg h1 hs.le]
  have h1 : cos f.x*sin f.x ≤ 0.5 := by nlinarith [sin_sq_add_cos_sq f.x,sq_nonneg (sin f.x-cos f.x)]
  have h2 : √2/2 < sin f.y := by
    rw [← sin_pi_div_four]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) f.yacute.le (by linarith [f.sum,f.yz])
  have h3 : 0.5 < sin f.y^2 := by nlinarith [rt2_sq,rt2_bounds.1]
  linarith [mul_le_mul_of_nonneg_right h1 hs.le,sin_le_one (2*f.z)]

private theorem single_price (ha : q ≤ f.a^2/4) (hb : f.b^2/4 < q) :
    √3+2*β*(π/3-f.z) ≤ f.Q ∧ (f.Q ≤ √3+2*β*(π/3-f.z) → f.RightIso) := by
  have hp := pi_pos
  have ht := sin_pos_of_pos_of_lt_pi (show 0 < 2*f.z by linarith [f.hz])
    (by linarith [f.zsmall])
  have h1 : sin f.y^2/sin f.z^2 ≤ coeff f.b := by
    unfold coeff
    rw [min_eq_left hb.le,div_le_div_iff₀ (by have := f.sz; positivity) (by norm_num)]
    unfold b
    linarith [mul_le_mul_of_nonneg_right f.sin_lower (sq_nonneg (sin f.y))]
  have h2 := mul_le_mul_of_nonneg_right h1 f.cy.le
  have h3 := le_mul_of_one_le_left f.cz.le (coeff_ge f.c2)
  have he : coeff f.a=q := min_eq_right ha
  have hi := angle_mix _ _ _ f.sum f.sx f.sy f.sz ht
  have hn := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ f.y-f.z by linarith [f.yz])
    (by linarith [f.sum,f.xpos,f.hz])
  have h4 := mul_nonneg hn (f.bracket hb).le
  have hd := mul_pos (mul_pos (pow_pos f.sz 2) f.sx) ht
  have h5 := div_nonneg h4 hd.le
  rw [← hi] at h5
  have hh : q*cot (π-2*f.z)+2*cot f.z = (2-β*cos (π-2*f.z))/sin (π-2*f.z) := by
    unfold q
    rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,cos_pi_sub,sin_pi_sub]
    have h := f.sz
    field_simp
    rw [sin_two_mul,cos_two_mul]
    ring
  have hu : √3+2*β*(π/3-f.z)=2+β*(π-2*f.z-π/2) := by linarith [beta_pi]
  have hq : (2-β*cos (π-2*f.z))/sin (π-2*f.z) ≤ f.Q := by
    rw [Q,he]; linarith
  by_cases hz : π-2*f.z=π/2
  · have heq : √3+2*β*(π/3-f.z)=(2-β*cos (π-2*f.z))/sin (π-2*f.z) := by
      rw [hu,hz]; simp
    refine ⟨heq.trans_le hq,fun h => ?_⟩
    have hyz : f.y=f.z := by
      by_contra hr
      have hd' := sin_pos_of_pos_of_lt_pi
        (show 0 < f.y-f.z by linarith [lt_of_le_of_ne f.yz (Ne.symm hr)])
        (by linarith [f.yacute,f.hz])
      have hg := div_pos (mul_pos hd' (f.bracket hb)) hd
      rw [← hi] at hg
      unfold Q at h
      rw [he] at h
      linarith
    apply (f.capped_large ha).2
    rw [show f.x=π/2 by linarith [f.sum]]
    rw [show f.z=π/4 by linarith] at h
    linarith
  have h6 := sharp_tangent (x:=π-2*f.z) (t:=β) (by linarith [beta_bounds.1])
    (by linarith [beta_bounds.2]) ⟨by linarith [f.zsmall],by linarith [f.hz]⟩ hz
  exact ⟨by linarith,fun h => by exfalso;linarith⟩

theorem twice_price :
    √3+2*β*(π/3-f.z) ≤ f.Q ∧ (f.Q = √3+2*β*(π/3-f.z) ↔ f.Equi ∨ f.RightIso) := by
  have hh : √3+2*β*(π/3-f.z) ≤ f.Q ∧
      (f.Q ≤ √3+2*β*(π/3-f.z) → f.Equi ∨ f.RightIso) := by
    rcases lt_or_ge (f.a^2/4) q with h|h
    · exact ⟨(f.small_acute h).1,fun h' => Or.inl ((f.small_acute h).2 h')⟩
    rcases lt_or_ge (f.b^2/4) q with hb|hb
    · exact ⟨(f.single_price h hb).1,fun h' => Or.inr ((f.single_price h hb).2 h')⟩
    have ht := double_cap f.xpos f.ypos f.hz f.sum f.zsmall
    have hv := le_mul_of_one_le_left f.cz.le (coeff_ge f.c2)
    have hq : √3+2*β*(π/3-f.z) < f.Q := by
      rw [Q,show coeff f.a = q from min_eq_right h,show coeff f.b=q from min_eq_right hb]
      linarith
    exact ⟨hq.le,fun h' => False.elim (not_lt.mpr h' hq)⟩
  refine ⟨hh.1,fun h => hh.2 h.le,fun h => ?_⟩
  rw [f.equality_iff.mpr h,dev]
  rcases h with h|h
  · rw [h.1,h.2.2.1]; simp
  rw [h.1,h.2.2.1,max_eq_left (by linarith [pi_pos])]
  ring

end Face

def trimPay (ρ : ℝ) (fs : List Face) := areaSum fs - ρ*stretchSum fs
def radius := (2:ℝ)-√3/2

private theorem one_trim (f : Face) (hx : π/2 ≤ f.x) {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius) :
    0 < f.area-ρ*f.stretch ∧
    (f.area-ρ*f.stretch ≤ 2*alpha → β*(π-f.x) < f.area-ρ*f.stretch) := by
  have hp := pi_pos
  have h := f.detour hx
  have hb : 2*sin f.x ≤ f.area := by
    unfold Face.area
    exact mul_le_mul_of_nonneg_right (by nlinarith [f.b2,f.c2]) f.sx.le
  have hv : ρ ≤ 1.134 := by unfold radius at h2; linarith [rt3_bounds.1]
  have hd : 0.66*sin f.x ≤ f.area-ρ*f.stretch := by
    rcases le_total f.stretch 0 with h'|h'
    · linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ ρ) h',f.sx]
    linarith [mul_le_mul_of_nonneg_right hv h',f.sx]
  refine ⟨by linarith [f.sx],fun ht => ?_⟩
  have hz : π-f.x < π/3 := by
    by_contra! hu
    have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ π/3) (by linarith) hu
    rw [sin_pi_div_three,sin_pi_sub] at hs
    unfold alpha at ht
    linarith [rt3_bounds.1]
  have hc := strictConcaveOn_sin_Icc.secant_strict_mono (a:=0) (x:=π-f.x) (y:=π/3)
    ⟨le_rfl,hp.le⟩ ⟨by linarith [f.xpi],by linarith⟩ ⟨by linarith,by linarith⟩
    (by linarith [f.xpi]) (by linarith) hz
  rw [sin_zero,sin_pi_div_three,sin_pi_sub,sub_zero,sub_zero,sub_zero,sub_zero] at hc
  have hr : 0.8 < (√3/2)/(π/3) := (lt_div_iff₀ (by linarith)).2 (by linarith [pi_lt_d2,rt3_bounds.1])
  have hu := (lt_div_iff₀ (sub_pos.mpr f.xpi)).mp (hr.trans hc)
  linarith [f.xpi,mul_lt_mul_of_pos_right beta_bounds.2 (sub_pos.mpr f.xpi)]

theorem Cuts.weight {fs l} (h : Cuts fs l) {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius) :
    0 ≤ trimPay ρ fs ∧ (trimPay ρ fs ≤ 2*alpha →
       2*alpha*debt l ≤ trimPay ρ fs ∧ (trimPay ρ fs ≤ 2*alpha*debt l → fs=[])) := by
  induction h with
  | start l h =>
    have hz : debt l = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact max_eq_left (by linarith [h a ha])
    simp [hz,trimPay,areaSum,stretchSum]
  | perm _ hp ih =>
    unfold debt at *
    rw [← (hp.map (fun x => max 0 (-x))).sum_eq]
    exact ih
  | @step fs x y l f hx _ ih =>
    have ht : debt ((x+scale*f.y)::(y+scale*f.z)::(scale*(f.x-π))::l) ≤
        debt (x::y::l)+scale*(π-f.x) := by
      have hd (a b : ℝ) (h : 0 < b) : max 0 (-(a+scale*b)) ≤ max 0 (-a) := by
        exact max_le_max le_rfl (by linarith [mul_pos scale_pos h])
      have hh : max 0 (-(scale*(f.x-π))) = -(scale*(f.x-π)) :=
        max_eq_right (by linarith [mul_pos scale_pos (sub_pos.mpr f.xpi)])
      simp only [debt,List.map_cons,List.sum_cons,hh]
      linarith [hd x f.y f.ypos,hd y f.z f.hz]
    have he : trimPay ρ (f::fs)=trimPay ρ fs+(f.area-ρ*f.stretch) := by
      simp [trimPay,areaSum,stretchSum];ring
    obtain ⟨ha,hb⟩ := one_trim f hx h1 h2
    rw [he]
    refine ⟨by linarith [ih.1],fun hz => ?_⟩
    specialize hb (by linarith [ih.1])
    have hc := (ih.2 (by linarith)).1
    rw [← rate,← alpha] at hb
    have hd := mul_le_mul_of_nonneg_left ht (by linarith [alpha_pos] : 0 ≤ 2*alpha)
    exact ⟨by linarith,fun h => by exfalso; linarith⟩

def target (n b : ℕ) (ρ : ℝ) := 2*√3*((n:ℝ)-1)+(2*ρ-√3)*b
namespace Mesh
variable {n : ℕ} (m : Mesh n)

def faceExcess := areaSum (faces m.tiles)-((faces m.tiles).length:ℝ)*√3
def rimExcess := m.outline-2*(m.b:ℝ)
def mosaic := m.removed=[] ∧ m.outline=2*(m.b:ℝ) ∧
      ∀ f ∈ faces m.tiles, f.Equi ∨ f.RightIso

theorem mosaic_bound (hm : m.mosaic) : 12*n ≤ cap m.b ∧ ¬Exceptional n m.b := by
  obtain ⟨hr,hb,hs⟩ := hm
  have hg : debt (exterior m.first m.rest) ≤ 0 := by
    have ha := m.cuts.account.1
    rw [hr] at ha
    simp only [areaSum,stretchSum,List.map_nil,List.sum_nil,sub_zero] at ha
    apply nonpos_of_mul_nonpos_right ha
    linarith [rt3_bounds.2]
  exact repr_bound m.euler (mosaic_form m.paved hg hb.le
    (fun a ha => hs a.f (List.mem_map_of_mem ha)))

theorem split_cost (ρ : ℝ) :
    m.A+ρ*m.P=target n m.b ρ + m.faceExcess+ρ*m.rimExcess+trimPay ρ m.removed := by
  have he : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,b]
    exact_mod_cast m.euler
  unfold A P faceExcess rimExcess target trimPay
  linarith [congrArg (fun x => x*√3) he]

theorem face_budget :
    2*alpha*m.r ≤ m.faceExcess ∧
    (m.faceExcess ≤ 2*alpha*m.r → ∀ f ∈ faces m.tiles, f.Equi ∨ f.RightIso) := by
  have hp := mul_le_mul_of_nonneg_left (peel_bounds m.peels).2 (by linarith [beta_bounds.1] : 0 ≤ β)
  have he : β*(m.r*(π/3))=2*alpha*m.r := by
    unfold alpha
    linarith [congrArg (fun u => u*(m.r:ℝ)) beta_pi]
  rw [he] at hp
  have h := grouped_area m.paired
  unfold faceExcess
  exact ⟨by linarith, fun ht => face_slack m.paired (by linarith)⟩

/-- The extra hypothesis is only used below the first arithmetic threshold,
at exceptional sizes with b+r=L. It is the first positive layer estimate,
excluding all deleted faces and using unit weight on excess boundary length. -/
def FirstLayer := Exceptional n (threshold n) → m.b < threshold n → m.b+m.r=threshold n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m.r ∧
      2*alpha*(m.r+(k:ℝ)) ≤ m.faceExcess+m.rimExcess ∧
      (m.faceExcess+m.rimExcess ≤ 2*alpha*(m.r+(k:ℝ)) →
        m.outline=2*(m.b:ℝ) ∧ ∀ f ∈ faces m.tiles, f.Equi ∨ f.RightIso)

private theorem weighted_round {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius)
    (h : m.faceExcess+ρ*m.rimExcess+trimPay ρ m.removed ≤ 2*alpha) :
    ¬Exceptional n m.b := by
  have hb : 0 ≤ m.rimExcess := sub_nonneg.mpr (border_min m.paved.lengths).1
  have hf := grouped_area m.paired
  have he : β*errSum (faces m.tiles) ≤ m.faceExcess := by unfold faceExcess; linarith
  have hr := le_mul_of_one_le_left hb h1
  have hp := m.face_budget.1
  have ha := alpha_pos
  have hu := m.cuts.weight h1 h2
  have hc := hu.2 (by linarith [mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) m.r)])
  have ht : 2*alpha*scale=β := rate
  rcases lt_or_ge m.error 1 with hx|hx
  · exact (repr_bound m.euler (round_small m.paved hx)).2
  have hq := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 2*alpha)
  unfold error at hq
  rw [← ht] at he
  refine (m.mosaic_bound ⟨hc.2 (by linarith [hc.1]),?_,?_⟩).2
  · have : m.rimExcess=0 := by linarith [hc.1]
    exact sub_eq_zero.mp this
  apply face_slack m.paired
  unfold faceExcess at he h
  rw [← ht]
  linarith [hc.1]

theorem weighted_steps (hn : 2 ≤ n) (hl : m.FirstLayer)
    {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius)
    (h : m.A+ρ*m.P ≤ target n (bestSteps n) ρ) : bestSteps n ≤ m.b := by
  by_contra! hlt
  have hp : bestSteps n ≤ threshold n + 1 := by unfold bestSteps; split <;> omega
  have hv := (threshold_bounds hn).1
  have hk : threshold n ≤ m.b+m.r := floor_bound hv (isoperimetric (peel_bounds m.peels).1)
  have hr : 0 ≤ m.rimExcess := sub_nonneg.mpr (border_min m.paved.lengths).1
  have hm := le_mul_of_one_le_left hr h1
  have hh := m.cuts.weight h1 h2
  have hh0 := hh.1
  have ha := alpha_pos
  have hs : m.faceExcess+ρ*m.rimExcess+trimPay ρ m.removed ≤
      2*alpha*((bestSteps n:ℝ)-m.b) := by
    have he : 2*ρ-√3 ≤ 2*alpha := by unfold radius at h2; unfold alpha; linarith
    have hg := mul_le_mul_of_nonneg_right he
      (sub_nonneg.mpr (show (m.b:ℝ) ≤ bestSteps n by exact_mod_cast hlt.le))
    rw [m.split_cost] at h
    unfold target at h
    linarith
  rcases le_or_gt (bestSteps n) (m.b+m.r) with hc|hc
  · have hx : (bestSteps n:ℝ) ≤ m.b+(m.r:ℝ) := by exact_mod_cast hc
    have hi := mul_le_mul_of_nonneg_left hx ha.le
    have hf := m.face_budget
    have hz : trimPay ρ m.removed ≤ 0 := by linarith [hf.1]
    have ht := hh.2 (by linarith)
    have hd := mul_nonneg ha.le (debt_nonneg (exterior m.first m.rest))
    have hz' : m.rimExcess=0 := by linarith [hf.1]
    have hq := m.mosaic_bound ⟨ht.2 (by linarith),sub_eq_zero.mp hz',hf.2 (by linarith)⟩
    have hy := floor_bound hv hq.1
    unfold bestSteps at hlt
    split at hlt
    · rename_i hex
      exact hq.2 (by rwa [show m.b=threshold n by omega])
    omega
  have ht : m.b+m.r=threshold n := by omega
  have hy : Exceptional n (threshold n) := by
    by_contra hn'
    rw [bestSteps,ite_eq_right hn'] at hc
    omega
  have he : bestSteps n=threshold n+1 := by rw [bestSteps,ite_eq_left hy]
  have hj : (bestSteps n:ℝ)-m.b=(m.r:ℝ)+1 := by
    have hz : (bestSteps n:ℝ) = (m.b:ℝ)+m.r+1 := by exact_mod_cast (show bestSteps n=m.b+m.r+1 by omega)
    linarith
  rw [hj] at hs
  rcases lt_or_ge m.b (threshold n) with hb|hb
  · obtain ⟨k,hk1,_,hpay,htie⟩ := hl hy hb ht
    have hkv : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have hku := mul_le_mul_of_nonneg_left hkv ha.le
    have hz : trimPay ρ m.removed ≤ 0 := by linarith
    have hd := mul_nonneg ha.le (debt_nonneg (exterior m.first m.rest))
    have ht' := (hh.2 (by linarith)).2 (by linarith)
    exact (not_le_of_gt hb) (floor_bound hv (m.mosaic_bound ⟨ht',htie (by linarith)⟩).1)
  rw [show m.r=0 by omega,Nat.cast_zero] at hs
  apply m.weighted_round h1 h2 (by linarith)
  rwa [show m.b=threshold n by omega]

theorem weighted (hn : 2 ≤ n) (hl : m.FirstLayer)
    {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius) :
    target n (bestSteps n) ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=target n (bestSteps n) ρ ↔ m.Sharp (bestSteps n)) := by
  have hback (h : m.Sharp (bestSteps n)) : m.A+ρ*m.P=target n (bestSteps n) ρ := by
    have hx := (certificate_theorem hn m).2.mpr h
    unfold candidate alpha at hx
    unfold target
    linarith [congrArg (fun t => (ρ-1)*t) h.2.2.1]
  rcases le_or_gt (m.A+ρ*m.P) (target n (bestSteps n) ρ) with h|h
  · have hb := m.weighted_steps hn hl h1 h2 h
    have hv := mul_le_mul_of_nonneg_left (show (bestSteps n:ℝ) ≤ m.b by exact_mod_cast hb)
      (show 0 ≤ 2*ρ-√3 by linarith [rt3_bounds.2])
    have hr : 0 ≤ m.rimExcess := sub_nonneg.mpr (border_min m.paved.lengths).1
    have ht := m.cuts.weight h1 h2
    have hf : 0 ≤ m.faceExcess := le_trans
      (mul_nonneg (by linarith [alpha_pos]) (Nat.cast_nonneg m.r)) m.face_budget.1
    have hu := le_mul_of_one_le_left hr h1
    rw [m.split_cost] at h
    unfold target at h
    have hz : trimPay ρ m.removed ≤ 0 := by linarith
    have hd := mul_nonneg alpha_pos.le (debt_nonneg (exterior m.first m.rest))
    have he := (ht.2 (by linarith [alpha_pos])).2 (by linarith)
    have hh : m.Sharp (bestSteps n) := by
      apply (certificate_theorem hn m).2.mp
      refine le_antisymm ?_ (certificate_theorem hn m).1
      have hw := m.split_cost 1
      have hm : trimPay 1 m.removed=0 := by simp [he,trimPay,areaSum,stretchSum]
      have hs : m.b=bestSteps n := by
        by_contra hn'
        have hl' : (bestSteps n:ℝ) < m.b := by exact_mod_cast (lt_of_le_of_ne hb (Ne.symm hn'))
        linarith [mul_lt_mul_of_pos_left hl' (show 0 < 2*ρ-√3 by linarith [rt3_bounds.2]),ht.1]
      unfold target at hw
      rw [hs,hm] at hw
      unfold candidate alpha
      linarith [ht.1]
    exact ⟨(hback hh).ge, fun _ => hh, hback⟩
  exact ⟨h.le,fun he => False.elim (h.ne' he),hback⟩

theorem ordinary_weighted (hn : 2 ≤ n) (ho : ¬Exceptional n (threshold n))
    {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius) :
    target n (bestSteps n) ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=target n (bestSteps n) ρ ↔ m.Sharp (bestSteps n)) :=
  m.weighted hn (fun h => False.elim (ho h)) h1 h2

end Mesh
end GroemerDisks
end
