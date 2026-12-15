module
public import GroemerDisks.Notch

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 3000000

namespace Notch

/-- A log of events at one tip after its creation. Other cuts can occur
anywhere in the list, including before the tip was created. -/
inductive Events (f : Face) : List Face → ℝ → Prop where
  | nil : Events f [] 0
  | away {fs g} (t : Face) (prior : Events f fs g) : Events f (t::fs) g
  | touch {fs g} (t : Face) (prior : Events f fs g)
      (leg : g=0 → t.a=f.b ∨ t.a=f.c) {w : ℝ} (base : w=t.y ∨ w=t.z) :
      Events f (t::fs) (g+scale*w)

theorem Events.bounds {f fs g} (h : Events f fs g) :
    0 ≤ g ∧ g ≤ widths fs ∧
    (0 < g → ∃ t ∈ fs, (t.a=f.b ∨ t.a=f.c) ∧ scale*t.z ≤ g) := by
  induction h with
  | nil => simp [widths]
  | @away fs g t _ ih =>
    refine ⟨ih.1,?_,fun hp => ?_⟩
    · rw [show widths (t::fs)=t.span+widths fs by simp [widths]]
      exact ih.2.1.trans (le_add_of_nonneg_left t.span_pos.le)
    obtain ⟨u,hu,hl,hb⟩ := ih.2.2 hp
    exact ⟨u,List.mem_cons_of_mem t hu,hl,hb⟩
  | @touch fs g t _ hl w hw ih =>
    have h1 : t.z ≤ w := by rcases hw with rfl|rfl;exact t.yz;exact le_rfl
    have h2 : w ≤ π-t.x := by rcases hw with rfl|rfl <;> linarith [t.sum,t.ypos,t.hz]
    have hv := mul_le_mul_of_nonneg_left h1 scale_pos.le
    have hp := mul_pos scale_pos (t.hz.trans_le h1)
    have hu : scale*w ≤ t.span := mul_le_mul_of_nonneg_left h2 scale_pos.le
    refine ⟨by linarith [ih.1],?_,fun _ => ?_⟩
    · rw [show widths (t::fs)=t.span+widths fs by simp [widths]]
      linarith [ih.2.1]
    rcases ih.1.eq_or_lt with he|he
    · exact ⟨t,List.mem_cons_self,hl he.symm,by linarith⟩
    obtain ⟨u,hu',hl',hb⟩ := ih.2.2 he
    exact ⟨u,List.mem_cons_of_mem t hu',hl',by linarith⟩

/-- Normalised gap minus π, with the negative sign representing a notch. -/
def Trace (cuts : List Face) (d : ℝ) :=
    0 ≤ d ∨ ∃ f fs g, cuts.Perm (f::fs) ∧ Events f fs g ∧ d=g-f.span

/-- Valence and the two geometric estimates on the retained triangles only. -/
structure Fan (cuts : List Face) (E : ℝ) (m : ℕ) (d : ℝ) : Prop where
  count : 4 ≤ m
  trace : Trace cuts d
  coarse : 4*alpha*((m:ℝ)-3+d) ≤ E
  fine : E ≤ 0.601 → 1.16*(π/3)*|(m:ℝ)-3+d| ≤ E

theorem Fan.rigid {cuts E m d} (h : Fan cuts E m d) (hw : wide cuts)
    (he : 0 ≤ E) (ht : E+trimPay critical cuts ≤ 1) :
    E=0 ∧ m=4 ∧ d= -1 ∧ trimPay critical cuts=1 ∧
    ∃ f, cuts=[f] ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2 := by
  have ha := h.coarse
  have hn : (4:ℝ) ≤ m := by exact_mod_cast h.count
  rcases h.trace with hg|⟨f,fs,g,hp,hs,hg⟩
  · have hb := mul_le_mul_of_nonneg_left (show 1 ≤ (m:ℝ)-3+d by linarith)
      (show 0 ≤ 4*alpha by linarith [alpha_pos])
    rw [cost_eq] at ht
    unfold alpha at ha hb
    exfalso
    linarith [(budget hw).1,rt3_bounds.2]
  have hm : wide (f::fs) := fun t hh => hw t (hp.mem_iff.mpr hh)
  have hh : History f fs g := ⟨hm f List.mem_cons_self,
    fun t hh => hm t (List.mem_cons_of_mem _ hh),hs.bounds.1,hs.bounds.2.1,hs.bounds.2.2⟩
  have hc : Angular m f.span g E := by
    have hi : (m:ℝ)-3-f.span+g=(m:ℝ)-3+d := by linarith
    refine ⟨h.count,he,by rw [hi]; exact ha,fun hx => ?_⟩
    rw [hi]
    exact (mul_le_mul_of_nonneg_right (show 1.21 ≤ 1.16*(π/3) by linarith [pi_gt_d2])
      (abs_nonneg _)).trans (h.fine hx)
  have hb : trimPay critical cuts=trimPay critical (f::fs) := by
    rw [cost_eq,cost_eq]; exact (hp.map Face.charge).sum_eq
  rw [hb] at ht ⊢
  obtain ⟨h0,hx,hb',hc',hg',hf,hm',ht'⟩ := unit_budget hh hc ht
  have hu : f.span=1 := by unfold Face.span;rw [hx];linarith [scale_pi]
  rw [hf] at hp
  exact ⟨h0,hm',by linarith,ht',f,List.perm_singleton.mp hp,hx,hb',hc'⟩

end Notch

theorem Cuts.wide {fs l} (h : Cuts fs l) : Notch.wide fs := by
  induction h with
  | start => simp [Notch.wide]
  | perm _ _ ih => exact ih
  | step f hx _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|hh
    · exact hx
    exact ih t hh

theorem Cuts.positive {fs l} (h : Cuts fs l) {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ 1.41) :
    0 ≤ trimPay ρ fs ∧ (trimPay ρ fs ≤ 0 → fs=[]) := by
  induction h with
  | start => simp [trimPay,areaSum,stretchSum]
  | perm _ _ ih => exact ih
  | @step fs x y l f hx _ ih =>
    have hu : 0 < f.area := by
      unfold Face.area
      exact mul_pos (by nlinarith [f.b2,f.c2]) f.sx
    have hv : 0 < f.area-ρ*f.stretch := by
      rcases le_total 0 f.stretch with hz|hz
      · linarith [mul_le_mul_of_nonneg_right h2 hz,f.detour hx]
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ρ by linarith) hz]
    rw [show trimPay ρ (f::fs) = trimPay ρ fs+(f.area-ρ*f.stretch) by
      simp [trimPay,areaSum,stretchSum];ring]
    exact ⟨by linarith [ih.1],fun _ => by exfalso; linarith [ih.1]⟩

def improved : ℝ := (16-5*√3)/6
def ordinary : ℝ := (8-3*√3)/2

theorem radii : 1 < improved ∧ improved < critical ∧ critical < ordinary ∧ ordinary < 1.41 := by
  unfold improved critical ordinary
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [rt3_bounds.1,rt3_bounds.2]

namespace Mesh
variable {n : ℕ} (m : Mesh n)

def retained (ρ : ℝ) := m.faceExcess+ρ*m.rimExcess

theorem retained_nonneg {ρ : ℝ} (hr : 1 ≤ ρ) :
    0 ≤ m.retained 1 ∧ m.retained 1 ≤ m.retained ρ := by
  have hb : 0 ≤ m.rimExcess := sub_nonneg.mpr (border_min m.paved.lengths).1
  have hf : 0 ≤ m.faceExcess := le_trans
    (mul_nonneg (by linarith [alpha_pos]) (Nat.cast_nonneg m.r)) m.face_budget.1
  unfold retained
  exact ⟨by linarith, add_le_add le_rfl (mul_le_mul_of_nonneg_right hr hb)⟩

/-- Additional plane-geometry hypotheses, separate from the original abstract mesh.
The layer price includes its equality test. The marked-vertex estimate is
needed only one step below the threshold and only at an exceptional size. -/
def LayersPaid := m.b < threshold n →
    4*alpha*((threshold n:ℝ)-m.b) ≤ m.retained 1 ∧
    (m.retained 1 ≤ 4*alpha*((threshold n:ℝ)-m.b) → m.removed=[] → m.mosaic)

def MarkedPaid := Exceptional n (threshold n) → m.b+1=threshold n →
    16*alpha/3 < m.retained 1

def HasFan := Exceptional n (threshold n) → m.b=threshold n →
    m.retained 1+trimPay critical m.removed ≤ 1 →
    ∃ k d, Notch.Fan m.removed (m.retained 1) k d

theorem missing_step (hx : Exceptional n (threshold n)) (hb : m.b=threshold n)
    (hf : m.HasFan) :
    target n (bestSteps n) critical ≤ m.A+critical*m.P ∧
    (m.A+critical*m.P=target n (bestSteps n) critical →
      m.retained critical=0 ∧ ∃ f, m.removed=[f] ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2) := by
  have hp : bestSteps n=m.b+1 := by rw [bestSteps,ite_eq_left hx,hb]
  have ht : target n (bestSteps n) critical = target n m.b critical+1 := by
    rw [hp]; unfold target critical; push_cast;ring
  rw [m.split_cost,ht]
  have hr := m.retained_nonneg crit_range.1.le
  unfold retained at *
  rcases le_or_gt (m.faceExcess+critical*m.rimExcess+trimPay critical m.removed) 1 with hh|hh
  · have hu : m.retained 1+trimPay critical m.removed ≤ 1 := by unfold retained; linarith [hr.2]
    obtain ⟨k,d,hk⟩ := hf hx hb hu
    obtain ⟨h0,_,_,hc,hf'⟩ := hk.rigid m.cuts.wide hr.1 hu
    unfold retained at h0
    exact ⟨by linarith [hr.2], fun _ => ⟨by linarith [hr.2],hf'⟩⟩
  exact ⟨by linarith,fun _ => by exfalso; linarith⟩

private theorem from_units (hn : 2 ≤ n) (hb : m.b ≠ bestSteps n)
    {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ < critical)
    (ht : target n (bestSteps n) critical ≤ m.A+critical*m.P) :
    target n (bestSteps n) ρ < m.A+ρ*m.P := by
  have hu := certificate_theorem hn m
  have hs : candidate n (bestSteps n) < m.A+m.P :=
    lt_of_le_of_ne hu.1 (fun h => hb (hu.2.mp h.symm).1)
  have hi := mul_lt_mul_of_pos_left hs (sub_pos.mpr h2)
  have hj := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h1)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr crit_range.1.le)
  unfold candidate alpha at hi
  unfold target at hj ⊢
  linarith only [hi,hj]

/-- A single argument for the ordinary and exceptional ranges. -/
theorem interval (hn : 2 ≤ n) (hl : m.LayersPaid) (hm : m.MarkedPaid) (hf : m.HasFan)
    {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ ordinary)
    (h3 : Exceptional n (threshold n) → ρ ≤ improved) :
    target n (bestSteps n) ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=target n (bestSteps n) ρ ↔ m.Sharp (bestSteps n)) := by
  have hback (h : m.Sharp (bestSteps n)) : m.A+ρ*m.P=target n (bestSteps n) ρ := by
    have hx := (certificate_theorem hn m).2.mpr h
    unfold candidate alpha at hx
    unfold target
    linarith [congrArg (fun t => (ρ-1)*t) h.2.2.1]
  rcases le_or_gt (m.A+ρ*m.P) (target n (bestSteps n) ρ) with h|h
  · have ht := m.cuts.positive h1 (h2.trans radii.2.2.2.le)
    have hr := m.retained_nonneg h1
    have hu : m.retained ρ+trimPay ρ m.removed ≤ (2*ρ-√3)*((bestSteps n:ℝ)-m.b) := by
      rw [m.split_cost] at h
      unfold target at h
      unfold retained
      linarith
    have hp : 0 < 2*ρ-√3 := by linarith [rt3_bounds.2]
    have hb : m.b=bestSteps n := by
      rcases lt_trichotomy m.b (bestSteps n) with hg|he|hg
      · exfalso
        have ha := alpha_pos
        have hL : m.b < threshold n := by
          by_contra! hh
          have hx : Exceptional n (threshold n) := by
            by_contra hh'
            rw [bestSteps,ite_eq_right hh'] at hg
            omega
          have hl' : m.b=threshold n := by rw [bestSteps,ite_eq_left hx] at hg; omega
          exact (not_lt_of_ge h) (m.from_units hn hg.ne h1 ((h3 hx).trans_lt radii.2.1)
            (m.missing_step hx hl' hf).1)
        have hs : (2*ρ-√3)*((bestSteps n:ℝ)-m.b) ≤ 4*alpha*((threshold n:ℝ)-m.b) := by
          by_cases hx : Exceptional n (threshold n)
          · have hw : 2*ρ-√3 ≤ 8*alpha/3 := by
              have hq := h3 hx
              unfold improved at hq
              unfold alpha
              linarith
            have hz := mul_le_mul_of_nonneg_right hw
              (sub_nonneg.mpr (show (m.b:ℝ) ≤ bestSteps n by exact_mod_cast hg.le))
            have hv : (bestSteps n:ℝ)=(threshold n:ℝ)+1 := by
              exact_mod_cast (show bestSteps n=threshold n+1 by rw [bestSteps,ite_eq_left hx])
            by_cases hi : m.b+1=threshold n
            · have hj : (m.b:ℝ)+1=(threshold n:ℝ) := by exact_mod_cast hi
              exfalso
              have hk : (bestSteps n:ℝ)-m.b=2 := by linarith
              rw [hk] at hz hu
              linarith [hm hx hi,hr.2,ht.1]
            have hj : (m.b:ℝ)+2 ≤ threshold n := by exact_mod_cast (show m.b+2 ≤ threshold n by omega)
            linarith [mul_le_mul_of_nonneg_left hj ha.le,congrArg (fun x => alpha*x) hv]
          rw [bestSteps,ite_eq_right hx]
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (by exact_mod_cast hL.le))
          unfold ordinary at h2
          unfold alpha
          linarith
        have hh := hl hL
        have hm' := hh.2 (by linarith [ht.1,hr.2]) (ht.2 (by linarith [hh.1,hr.2]))
        exact hL.not_ge (floor_bound (threshold_bounds hn).1 (m.mosaic_bound hm').1)
      · exact he
      have hh : (bestSteps n:ℝ) < m.b := by exact_mod_cast hg
      linarith [hr.1,hr.2,ht.1,mul_neg_of_pos_of_neg hp (sub_neg.mpr hh)]
    rw [hb,sub_self,mul_zero] at hu
    have hv := ht.2 (by linarith [hr.1,hr.2])
    have hw := m.split_cost 1
    have hz : trimPay 1 m.removed=0 := by simp [hv,trimPay,areaSum,stretchSum]
    have hh : m.Sharp (bestSteps n) := by
      apply (certificate_theorem hn m).2.mp
      rw [hb,hz] at hw
      unfold retained at hr hu
      unfold candidate alpha
      unfold target at hw
      linarith [hr.1,hr.2,ht.1]
    exact ⟨(hback hh).ge,fun _ => hh,hback⟩
  exact ⟨h.le,fun he => False.elim (h.ne' he),hback⟩

end Mesh
end GroemerDisks
end
