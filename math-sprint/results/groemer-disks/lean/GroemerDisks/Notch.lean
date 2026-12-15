module
public import GroemerDisks.Prices

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 3000000

/-- The radius where a deleted lattice corner ties the Groemer value. -/
def critical : ℝ := (1+√3)/2

theorem crit_range : 1 < critical ∧ critical < 1.37 := by
  unfold critical
  constructor <;> linarith [rt3_bounds.1,rt3_bounds.2]

namespace Notch

def profile (v : ℝ) := 2*sin v - 4*critical*(1-cos (v/2))

theorem at_third : profile (π/3) = 1 := by
  unfold profile critical
  rw [show π/3/2=π/6 by ring,sin_pi_div_three,cos_pi_div_six]
  linarith [rt3_sq]

theorem at_half : 0.399 < profile (π/2) := by
  unfold profile critical
  rw [show π/2/2=π/4 by ring,sin_pi_div_two,cos_pi_div_four]
  have ht : (√3 : ℝ) < 1.7321 := by nlinarith [rt3_sq,rt3_bounds.1]
  have hs : (1.4142 : ℝ) < √2 := by nlinarith [rt2_sq,rt2_bounds.1]
  nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < (1:ℝ)+√3 by positivity)]

theorem chord {x y a b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/2)
    (hy : 0 ≤ y) (hy' : y ≤ π/2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=1) : a*profile x+b*profile y ≤ profile (a*x+b*y) := by
  have hp := pi_pos
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show x ∈ Set.Icc (0:ℝ) π from ⟨hx,by linarith⟩)
    (show y ∈ Set.Icc (0:ℝ) π from ⟨hy,by linarith⟩) ha hb hs
  have h' := strictConcaveOn_cos_Icc.concaveOn.2
    (show x/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
    (show y/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩) ha hb hs
  simp only [smul_eq_mul] at h h'
  rw [show a*(x/2)+b*(y/2)=(a*x+b*y)/2 by ring] at h'
  unfold profile
  linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ critical by linarith [crit_range.1]),
    congrArg (fun t => critical*t) hs]

theorem rescale (v : ℝ) : scale*v*(π/3) = v := by
  linarith [congrArg (fun t => v*t) scale_pi]

theorem first_chord {v : ℝ} (hv : 0 ≤ v) (hu : scale*v ≤ 1) :
    scale*v ≤ profile v := by
  have hp := pi_pos
  have h := chord (x:=0) le_rfl (by linarith) (y:=π/3) (by linarith)
    (by linarith) (sub_nonneg.mpr hu) (mul_nonneg scale_pos.le hv) (by ring)
  rw [mul_zero,zero_add,rescale,at_third,show profile 0 = 0 by simp [profile]] at h
  linarith

theorem second_chord {v : ℝ} (hu : 1 ≤ scale*v) (hv : scale*v ≤ 1.5) :
    0.399 < profile v ∧ 1-1.202*(scale*v-1) ≤ profile v := by
  have hp := pi_pos
  have ht := chord (x:=π/3) (by linarith) (by linarith) (y:=π/2) (by linarith) le_rfl
    (show 0 ≤ 3-2*(scale*v) by linarith) (show 0 ≤ 2*(scale*v-1) by linarith) (by ring)
  rw [at_third,show (3-2*(scale*v))*(π/3)+2*(scale*v-1)*(π/2) = v by linarith [rescale v]] at ht
  have hl := mul_le_mul_of_nonneg_left at_half.le (show 0 ≤ 2*(scale*v-1) by linarith)
  refine ⟨?_,by linarith⟩
  rcases hv.eq_or_lt with he | h
  · rw [he] at ht; linarith [at_half]
  linarith

end Notch
namespace Face
open Notch
variable (f : Face)

def span := scale*(π-f.x)
def charge := f.area-critical*f.stretch
def factor := f.b*f.c/4

theorem span_pos : 0 < f.span := mul_pos scale_pos (sub_pos.mpr f.xpi)

theorem span_max (hx : π/2 ≤ f.x) : f.span ≤ 1.5 := by
  unfold span
  linarith [mul_le_mul_of_nonneg_left hx scale_pos.le,scale_pi]

theorem factor_ge : 1 ≤ f.factor := by
  unfold factor
  nlinarith [f.b2,f.c2]

theorem base (_hx : π/2 ≤ f.x) :
    (f.b+f.c)*cos ((π-f.x)/2) ≤ f.a := by
  have he : f.a^2 - ((f.b+f.c)*cos ((π-f.x)/2))^2 =
      (f.b-f.c)^2*(1-cos (π-f.x))/2 := by
    rw [mul_pow,cos_sq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_pi_sub]
    linear_combination f.coslaw
  have hp := mul_nonneg (sq_nonneg (f.b-f.c)) (sub_nonneg.mpr (cos_le_one (π-f.x)))
  by_contra! hg
  nlinarith [f.a2]

theorem base2 (hx : π/2 ≤ f.x) : 2*√2 ≤ f.a := by
  have h := cos_le_cos_of_nonneg_of_le_pi (x:=(π-f.x)/2) (y:=π/4)
    (by linarith [f.xpi]) (by linarith [pi_pos]) (by linarith)
  rw [cos_pi_div_four] at h
  nlinarith [f.base hx,f.b2,f.c2,rt2_bounds.1,
    mul_nonneg (show 0 ≤ f.b+f.c-4 by linarith [f.b2,f.c2])
      (show 0 ≤ cos ((π-f.x)/2) by linarith [rt2_bounds.1])]

theorem base3 (hx : π/2 ≤ f.x) (hu : f.span ≤ 1) : 2*√3 ≤ f.a := by
  unfold span at hu
  have h := cos_le_cos_of_nonneg_of_le_pi (x:=(π-f.x)/2) (y:=π/6)
    (by linarith [f.xpi]) (by linarith [pi_pos])
    (by linarith [rescale (π-f.x),mul_le_mul_of_nonneg_right hu pi_pos.le])
  rw [cos_pi_div_six] at h
  linarith [f.base hx,rt3_bounds.1,
    mul_nonneg (show 0 ≤ f.b+f.c-4 by linarith [f.b2,f.c2])
      (show 0 ≤ cos ((π-f.x)/2) by linarith [rt3_bounds.1])]

theorem sharp_charge (hx : π/2 ≤ f.x) :
    f.factor*profile (π-f.x) ≤ f.charge := by
  have hh : f.stretch ≤ f.b*f.c*(1-cos ((π-f.x)/2)) := by
    unfold stretch
    linarith [f.base hx,mul_nonneg (show 0 ≤ f.b*f.c-(f.b+f.c) by nlinarith [f.b2,f.c2])
      (sub_nonneg.mpr (cos_le_one ((π-f.x)/2)))]
  unfold factor profile charge area
  rw [sin_pi_sub]
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ critical by linarith [crit_range.1])]

theorem price_small (hx : π/2 ≤ f.x) (hu : f.span ≤ 1) :
    f.factor*f.span ≤ f.charge ∧ f.span ≤ f.charge := by
  have h := (mul_le_mul_of_nonneg_left (first_chord (sub_nonneg.mpr f.xpi.le) hu)
    (show 0 ≤ f.factor by linarith [f.factor_ge])).trans (f.sharp_charge hx)
  change f.factor*f.span ≤ f.charge at h
  exact ⟨h,by linarith [mul_le_mul_of_nonneg_right f.factor_ge f.span_pos.le]⟩

theorem price_large (hx : π/2 ≤ f.x) (hu : 1 ≤ f.span) :
    0.399*f.factor < f.charge ∧ 0.399 < f.charge ∧
    1-1.202*(f.span-1) ≤ f.charge ∧
    f.factor*(1-1.202*(f.span-1)) ≤ f.charge := by
  obtain ⟨ha,hb⟩ := second_chord (v:=π-f.x) hu (f.span_max hx)
  have hp : 0 < f.factor := by linarith [f.factor_ge]
  have ht := f.sharp_charge hx
  change 1-1.202*(f.span-1) ≤ profile (π-f.x) at hb
  have hh := mul_lt_mul_of_pos_left ha hp
  refine ⟨by linarith,by linarith [f.factor_ge],?_,(mul_le_mul_of_nonneg_left hb hp.le).trans ht⟩
  linarith [mul_le_mul_of_nonneg_right f.factor_ge (show 0 ≤ profile (π-f.x) by linarith)]

theorem charge_pos (hx : π/2 ≤ f.x) : 0 < f.charge := by
  rcases le_total f.span 1 with h|h
  · exact f.span_pos.trans_le (f.price_small hx h).2
  linarith [(f.price_large hx h).2.1]

/-- A nearly right second deletion with little budget must have two sizeable base angles. -/
theorem growth_floor (hx : π/2 ≤ f.x) (hu : 1 ≤ f.span) (hc : f.charge < 0.436) :
    0.56 ≤ scale*f.z := by
  have h := f.price_large hx hu
  have hs : 1.46 < f.span := by linarith [h.2.2.1]
  have hk : f.factor < 1.1 := by linarith [h.1]
  unfold factor at hk
  have hb : f.b < 2.2 := by nlinarith [f.c2,f.b2]
  by_contra! hz
  have hz' : f.z < 0.59 := by
    linarith [rescale f.z,mul_lt_mul_of_pos_right hz pi_pos,pi_lt_d2]
  have hy : π/4 ≤ f.y := by
    unfold span at hs
    have ht := mul_lt_mul_of_pos_right hs pi_pos
    linarith [rescale (π-f.x),f.sum,pi_pos,mul_lt_mul_of_pos_right hz pi_pos,rescale f.z]
  have hsin := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos] : -(π/2) ≤ π/4) f.yacute.le hy
  rw [sin_pi_div_four] at hsin
  have hby := mul_le_mul_of_nonneg_left (show 0.707 ≤ sin f.y by linarith [rt2_bounds.1]) f.hd.le
  have hcz := mul_le_mul_of_nonneg_left (show sin f.z ≤ 0.59 by linarith [sin_le f.hz.le]) f.hd.le
  unfold b at hb
  linarith [f.short]

theorem leg_cost {t : Face} (hl : t.a=f.b ∨ t.a=f.c) : t.a/2 ≤ f.factor := by
  unfold factor
  rcases hl with h|h <;> rw [h] <;> nlinarith [f.c2,f.b2]

end Face

namespace Notch
def wide (fs : List Face) := ∀ t ∈ fs, π/2 ≤ t.x
def bill (fs : List Face) := (fs.map Face.charge).sum
def widths (fs : List Face) := (fs.map Face.span).sum

theorem cost_eq (fs : List Face) : trimPay critical fs = bill fs := by
  induction fs with
  | nil => simp [trimPay,areaSum,stretchSum,bill]
  | cons f fs ih =>
    simp only [trimPay,areaSum,stretchSum,bill,List.map_cons,List.sum_cons,Face.charge] at *
    linarith

theorem budget {fs : List Face} (hw : wide fs) :
    0 ≤ bill fs ∧ (bill fs ≤ 0 → fs=[]) ∧ (bill fs ≤ 0.31 → widths fs ≤ bill fs) ∧
    ∀ t ∈ fs, t.charge ≤ bill fs := by
  induction fs with
  | nil => simp [bill,widths]
  | cons f fs ih =>
    have hx := hw f (List.mem_cons_self)
    obtain ⟨hp,_,hm,ht⟩ := ih (fun t h => hw t (List.mem_cons_of_mem _ h))
    have hf := f.charge_pos hx
    rw [show bill (f::fs)=f.charge+bill fs by simp [bill],
        show widths (f::fs)=f.span+widths fs by simp [widths]]
    refine ⟨by linarith,fun _ => by exfalso; linarith,fun h => ?_,fun t h => ?_⟩
    · have hu : f.span ≤ 1 := by
        by_contra! he
        linarith [(f.price_large hx he.le).2.1]
      exact add_le_add (f.price_small hx hu).2 (hm (by linarith))
    rcases List.mem_cons.mp h with rfl|he
    · linarith
    linarith [ht t he]

/-- 'f' created the exterior gap. 'fs' contains all other deletions.
'g' measures subsequent growth in units of π/3. At the first increase
a leg of f is the edge being erased and one of the base angles is added. -/
structure History (f : Face) (fs : List Face) (g : ℝ) : Prop where
  created : π/2 ≤ f.x
  other : wide fs
  lower : 0 ≤ g
  upper : g ≤ widths fs
  first : 0 < g → ∃ t ∈ fs, (t.a=f.b ∨ t.a=f.c) ∧ scale*t.z ≤ g

/-- The two incident-angle estimates. The second is required only in
the short-edge regime. The input m counts incident triangles. -/
structure Angular (m : ℕ) (u g E : ℝ) : Prop where
  count : 4 ≤ m
  nonneg : 0 ≤ E
  coarse : 4*alpha*((m:ℝ)-3-u+g) ≤ E
  fine : E ≤ 0.601 → 1.21*|(m:ℝ)-3-u+g| ≤ E

private theorem large_impossible {f : Face} {fs : List Face} {g E : ℝ} {m : ℕ}
    (h : History f fs g) (ha : Angular m f.span g E)
    (ht : E+f.charge+bill fs ≤ 1) (hu : 1 < f.span) : False := by
  obtain ⟨hs,_,hw,hh⟩ := budget h.other
  obtain ⟨hf,hc,hl,hf'⟩ := f.price_large h.created hu.le
  have he := ha.nonneg
  have hb := ha.fine (by linarith)
  have hp := h.lower
  have hn : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast ha.count
  have h1 := le_abs_self ((m:ℝ)-3-f.span+g)
  have h2 := neg_le_abs ((m:ℝ)-3-f.span+g)
  have hm : m=4 := by
    by_contra h5
    have h5' : (5:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 5 ≤ m by have := ha.count; omega)
    linarith [f.span_max h.created]
  have hm' : (m:ℝ)=4 := by exact_mod_cast hm
  have hg : 0 < g := by by_contra! hz; linarith
  obtain ⟨t,hmem,hleg,hgrow⟩ := h.first hg
  have htx := h.other t hmem
  have hv := hh t hmem
  have hleg' := f.leg_cost hleg
  rcases le_total t.span 1 with hz|hz
  · have hk : 1.732 < f.factor := by linarith [t.base3 htx hz,rt3_bounds.1]
    have hu' : 1.35 < f.span := by
      by_contra! hu'
      have hi := mul_le_mul_of_nonneg_left (show 0.579 ≤ 1-1.202*(f.span-1) by linarith)
        (show 0 ≤ f.factor by linarith)
      linarith
    have hd := hw (by linarith)
    linarith [h.upper]
  have hk : 1.414 < f.factor := by linarith [t.base2 htx,rt2_bounds.1]
  have ht' : t.charge < 0.436 := by linarith
  have hz' := t.growth_floor htx hz ht'
  linarith [f.span_max h.created,(t.price_large htx hz).2.1]

/-- Rigidity of the unit budget, including the exact angle, the two legs,
the number of remaining triangles at the tip, and absence of other cuts. -/
theorem unit_budget {f : Face} {fs : List Face} {g E : ℝ} {m : ℕ}
    (h : History f fs g) (ha : Angular m f.span g E)
    (ht : E+trimPay critical (f::fs) ≤ 1) :
    E=0 ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2 ∧ g=0 ∧ fs=[] ∧ m=4 ∧
    trimPay critical (f::fs)=1 := by
  have ht' : trimPay critical (f::fs)=f.charge+bill fs := by rw [cost_eq];simp [bill]
  rw [ht'] at ht ⊢
  rcases le_or_gt f.span 1 with hu|hu
  · obtain ⟨hs,hz,_,_⟩ := budget h.other
    obtain ⟨hf,hf'⟩ := f.price_small h.created hu
    have hp := h.lower
    have hn : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast ha.count
    have hl : 1.06*((m:ℝ)-3-f.span+g) ≤ E :=
      (mul_le_mul_of_nonneg_right (show 1.06 ≤ 4*alpha by unfold alpha; linarith [rt3_bounds.2])
        (show 0 ≤ (m:ℝ)-3-f.span+g by linarith)).trans ha.coarse
    have hv : f.span=1 := by linarith
    have hm : (m:ℝ)=4 := by linarith
    have hx : f.x=2*π/3 := by
      have hr := rescale (π-f.x)
      unfold Face.span at hv
      rw [hv] at hr
      linarith
    rw [hv,mul_one] at hf
    have hk : f.factor ≤ 1 := by linarith
    unfold Face.factor at hk
    have hb : f.b=2 := by nlinarith [f.c2,f.b2]
    exact ⟨by linarith,hx,hb,by linarith [f.cb,f.c2],by linarith,hz (by linarith),
      by exact_mod_cast hm,by linarith⟩
  exact (large_impossible h ha (by linarith) hu).elim

end Notch
end GroemerDisks
end

