module
public import GroemerDisks

@[expose] public section
noncomputable section
namespace GroemerDisks.Defects
open Real
set_option maxHeartbeats 3000000

def tau : ℝ := π/3
def unit : ℝ := 0.956*tau
def radius : ℝ := √3/2+0.405

theorem constants : 1.001 < unit ∧ 0.429 < 0.8*tau-0.408 ∧
    improved < radius ∧ radius < critical ∧ 2*radius-√3=0.81 := by
  unfold unit tau improved radius critical
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [pi_gt_d4,rt3_bounds.1,rt3_bounds.2]

/-- One central radial edge occurs for each letter except the two ends of a run. -/
def central (runs : List ℕ) := (runs.map (fun z => z-2)).sum

theorem central_le (runs : List ℕ) : central runs ≤ runs.sum-2 := by
  induction runs with
  | nil => simp [central]
  | cons x l ih =>
    simp only [central,List.map_cons,List.sum_cons] at *
    omega

theorem ring_le {D : ℕ} {runs : List ℕ} (h : runs.sum + 4 ≤ D) :
    central runs ≤ D-6 := by
  have := central_le runs
  omega

/-- After the base prices at the two ends of the shared edge cancel,
only the signed sum of the deviations survives. -/
theorem pairing {x y d w b : ℝ} (hx : 0.956*w-b ≤ x) (hy : 0.8*d+b ≤ y) :
    0.956*w+0.8*d ≤ x+y := by linarith

theorem mixed {x y a b p u i : ℝ}
    (hx : 0.956*a+0.8*b+p-u ≤ x) (hy : 0.8*i+u ≤ y) :
    0.956*a+0.8*(b+i)+p ≤ x+y := by linarith

/-- The abstract triangle ledger keeps both incoming and outgoing prices. -/
structure Row where
  surplus : ℝ
  angleCost : ℝ
  give : ℝ
  take : ℝ
  penalty : ℝ
  paid : angleCost + give - take - penalty ≤ surplus

theorem sum_rows (r : List Row) :
    (r.map Row.angleCost).sum + (r.map Row.give).sum -
    (r.map Row.take).sum - (r.map Row.penalty).sum ≤ (r.map Row.surplus).sum := by
  induction r with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    linarith [x.paid]

structure Ledger (E price loss : ℝ) where
  rows : List Row
  rim : ℝ
  covers : price ≤ (rows.map Row.angleCost).sum
  transfers : (rows.map Row.take).sum ≤ (rows.map Row.give).sum + rim
  losses : (rows.map Row.penalty).sum ≤ loss
  estimate : (rows.map Row.surplus).sum+rim ≤ E

theorem total {E price loss : ℝ} (r : Ledger E price loss) : price-loss ≤ E := by
  linarith [r.covers,r.transfers,r.losses,r.estimate,sum_rows r.rows]

/-- Data supplied by the planar arguments. In the special case j=1
the independent two-unit ledger is required. -/
inductive Estimate (E j : ℝ) : Prop where
  | full (r : Ledger E (unit*(j+1)) 0)
  | chords (hj : 2 ≤ j) (h : ℝ) (hh : 1 ≤ h) (r : Ledger E (unit*(j+h)) (0.563*h))
  | ring (hj : 2 ≤ j) (D : ℕ) (runs : List ℕ) (hd : 7 ≤ D)
      (h : runs.sum+4 ≤ D)
      (r : Ledger E (unit*j + 0.8*tau*((D:ℝ)-6)) (0.408*(central runs:ℝ)))

theorem ring_price {D : ℕ} {runs : List ℕ} (hd : 7 ≤ D) (h : runs.sum+4 ≤ D) :
    0.429 < 0.8*tau*((D:ℝ)-6)-0.408*(central runs:ℝ) := by
  have h1 : (7:ℝ) ≤ D := by exact_mod_cast hd
  have h2 : (central runs:ℝ)+6 ≤ D := by
    exact_mod_cast (show central runs+6 ≤ D by have := ring_le h; omega)
  have hh := mul_lt_mul_of_pos_right constants.2.1 (show 0 < (D:ℝ)-6 by linarith)
  linarith

theorem strict {E j : ℝ} (hj : 1 ≤ j) (price : Estimate E j) :
    0.81*(j+1) < E ∧ (j=1 → 2 < E) := by
  have h0 := mul_lt_mul_of_pos_right constants.1 (show 0 < j by linarith)
  cases price with
  | full r => constructor <;> try intro
              all_goals linarith [constants.1,total r]
  | chords _ h hh r =>
    have ht := mul_lt_mul_of_pos_right constants.1 (show 0 < h by linarith)
    exact ⟨by linarith [total r],by intro;linarith⟩
  | ring _ D runs hd h r =>
    exact ⟨by linarith [total r,ring_price hd h],by intro;linarith⟩

variable {n : ℕ} (m : Mesh n)

def Input := m.b < threshold n → m.A+critical*m.P ≤ target n (bestSteps n) critical →
    Estimate (m.retained 1) ((threshold n:ℝ)-m.b)

theorem one_step (hx : Exceptional n (threshold n)) (hp : Input m)
    (hb : m.b+1=threshold n) :
    target n (bestSteps n) critical < m.A+critical*m.P := by
  by_contra! hh
  have hj : (threshold n:ℝ)-m.b=1 := by
    have h : (m.b:ℝ)+1=threshold n := by exact_mod_cast hb
    linarith
  have hg := (strict (by linarith : (1:ℝ) ≤ (threshold n:ℝ)-m.b)
    (hp (by omega) hh)).2 hj
  have ht := m.cuts.positive crit_range.1.le (show critical ≤ 1.41 by linarith [crit_range.2])
  have hr := (m.retained_nonneg crit_range.1.le).2
  have hs : bestSteps n=m.b+2 := by rw [bestSteps,ite_eq_left hx]; omega
  rw [m.split_cost,hs] at hh
  unfold target at hh
  unfold Mesh.retained at hg hr
  unfold critical at *
  push_cast at hh
  linarith [ht.1]

theorem at_critical (hn : 2 ≤ n) (hb : m.b ≠ bestSteps n)
    {ρ : ℝ} (hl : 1 ≤ ρ) (hu : ρ < critical)
    (h : m.A+ρ*m.P ≤ target n (bestSteps n) ρ) :
    m.A+critical*m.P < target n (bestSteps n) critical := by
  have hi := certificate_theorem hn m
  have hs : candidate n (bestSteps n) < m.A+m.P :=
    lt_of_le_of_ne hi.1 (fun he => hb (hi.2.mp he.symm).1)
  unfold candidate alpha at hs
  unfold target at *
  have hd : m.P < 2*(bestSteps n:ℝ) := by
    by_contra! hg
    linarith [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hl)]
  linarith [mul_lt_mul_of_pos_left hd (sub_pos.mpr hu)]

/-- New parametric comparison, conditional on the supplied geometric ledgers
and the one-cut fan hypothesis from the parent manuscript. -/
theorem interval (hn : 2 ≤ n) (hx : Exceptional n (threshold n))
    (hp : Input m) (hf : m.HasFan)
    {ρ : ℝ} (hl : 1 ≤ ρ) (hu : ρ ≤ radius) :
    target n (bestSteps n) ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=target n (bestSteps n) ρ ↔ m.Sharp (bestSteps n)) := by
  have hback (h : m.Sharp (bestSteps n)) : m.A+ρ*m.P=target n (bestSteps n) ρ := by
    have he := (certificate_theorem hn m).2.mpr h
    unfold candidate alpha at he
    unfold target
    linarith [congrArg (fun t => (ρ-1)*t) h.2.2.1]
  have hR := hu.trans_lt constants.2.2.2.1
  rcases le_or_gt (m.A+ρ*m.P) (target n (bestSteps n) ρ) with h|h
  · have ht := m.cuts.positive hl (show ρ ≤ 1.41 by linarith [crit_range.2])
    have hr := m.retained_nonneg hl
    have bound : m.retained ρ + trimPay ρ m.removed ≤
        (2*ρ-√3)*((bestSteps n:ℝ)-m.b) := by
      rw [m.split_cost] at h
      unfold target at h
      unfold Mesh.retained
      linarith
    have hb : m.b=bestSteps n := by
      by_contra he
      have hc := at_critical m hn he hl hR h
      have hb' : m.b < bestSteps n := by
        by_contra! hg
        have hi : (bestSteps n : ℝ) < m.b := by exact_mod_cast lt_of_le_of_ne hg (Ne.symm he)
        have hm := mul_neg_of_pos_of_neg (by linarith [rt3_bounds.2] : 0 < 2*ρ-√3)
          (sub_neg.mpr hi)
        linarith [hr.1,hr.2,ht.1]
      have hs : bestSteps n=threshold n+1 := by rw [bestSteps,ite_eq_left hx]
      have hb'' : m.b < threshold n := by
        by_contra! hg
        exact hc.not_ge (m.missing_step hx (by omega) hf).1
      have hc' : (m.b:ℝ)+1 ≤ threshold n := by exact_mod_cast hb''
      have hd := (strict (show (1:ℝ) ≤ (threshold n:ℝ)-m.b by linarith)
        (hp hb'' hc.le)).1
      have hu' : 2*ρ-√3 ≤ 0.81 := by linarith [constants.2.2.2.2]
      have hq : (bestSteps n:ℝ)=(threshold n:ℝ)+1 := by exact_mod_cast hs
      have hh := mul_le_mul_of_nonneg_right hu'
        (show 0 ≤ (bestSteps n:ℝ)-m.b by linarith)
      linarith [hr.2,ht.1]
    rw [hb,sub_self,mul_zero] at bound
    have hv := ht.2 (by linarith [hr.1,hr.2])
    have hw := m.split_cost 1
    have hz : trimPay 1 m.removed=0 := by simp [hv,trimPay,areaSum,stretchSum]
    have hh : m.Sharp (bestSteps n) := by
      apply (certificate_theorem hn m).2.mp
      rw [hb,hz] at hw
      unfold Mesh.retained at hr bound
      unfold candidate alpha
      unfold target at hw
      linarith [hr.1,hr.2,ht.1]
    exact ⟨(hback hh).ge,fun _ => hh,hback⟩
  exact ⟨h.le,fun he => False.elim (h.ne' he),hback⟩

end GroemerDisks.Defects
end
#print axioms GroemerDisks.Defects.constants
#print axioms GroemerDisks.Defects.central_le
#print axioms GroemerDisks.Defects.ring_le
#print axioms GroemerDisks.Defects.pairing
#print axioms GroemerDisks.Defects.mixed
#print axioms GroemerDisks.Defects.sum_rows
#print axioms GroemerDisks.Defects.total
#print axioms GroemerDisks.Defects.ring_price
#print axioms GroemerDisks.Defects.strict
#print axioms GroemerDisks.Defects.one_step
#print axioms GroemerDisks.Defects.at_critical
#print axioms GroemerDisks.Defects.interval
