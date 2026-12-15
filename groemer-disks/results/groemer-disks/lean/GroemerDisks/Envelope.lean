module
public import GroemerDisks.Attainment
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {x a b c : ℂ}

def loss (h : Height) (p q r x : ℂ) : ℝ := gap h p q r x / orient p q r

theorem Cell.loss_eq (f : Cell S h p q r) {u : ℂ} (hq : slack h p u q=0)
    (hr : slack h p u r=0) (x : ℂ) :
    loss h p q r x = slack h p u x := by
  rw [loss,gap_slack _ _ _ _ _ u,hq,hr,mul_zero,mul_zero,sub_zero,sub_zero]
  exact (div_eq_iff f.pos.ne').mpr (mul_comm _ _)

theorem Cell.loss_cycle (f : Cell S h p q r) (x : ℂ) :
    loss h q r p x = loss h p q r x := by
  obtain ⟨u,_,hq,hr⟩ := f.witness
  rw [f.loss_eq hq hr,f.cycle.loss_eq (u:=u)
    (by rw [slack_move h p q,hr,hq,sub_zero])
    (by rw [slack_move h p q,slack_self,hq,sub_zero]),slack_move h p q,hq,sub_zero]

theorem Cell.above (f : Cell S h p q r) (hx : x ∈ S) :
    0 ≤ loss h p q r x := div_nonneg (f.gap_nonneg hx) f.pos.le

theorem Cell.contact (g : Regular S h) (f : Cell S h p q r) (hx : x ∈ S)
    (e : loss h p q r x=0) : x=p ∨ x=q ∨ x=r := by
  rw [loss,div_eq_iff f.pos.ne',zero_mul] at e
  by_contra! he
  exact g.generic _ f.first _ f.second _ f.third _ hx f.pos he.1 he.2.1 he.2.2 e

theorem Cell.bary (f : Cell S h p q r) (d : Cell S h a b c) (x : ℂ) :
    orient p q r * (loss h a b c x - loss h p q r x) =
      orient q r x * loss h a b c p + orient r p x * loss h a b c q +
      orient p q x * loss h a b c r := by
  obtain ⟨u,_,hq,hr⟩ := d.witness
  have ht : orient q r x + orient r p x + orient p q x = orient p q r := by
    simp only [orient,det,Complex.sub_re,Complex.sub_im]; ring
  have h1 : orient p x r = orient r p x := (rotate r p x)
  rw [mul_sub,show orient p q r * loss h p q r x = gap h p q r x by
    rw [loss,mul_div_cancel₀ _ f.pos.ne'],gap_slack _ _ _ _ _ u,h1]
  simp only [d.loss_eq hq hr,slack_move h a p]
  linarith only [congrArg (· * slack h a u p) ht]

theorem hull_left (h0 : ∀ y ∈ S, orient p q y ≤ 0)
    (hx : x ∈ convexHull ℝ (↑S : Set ℂ)) : orient p q x ≤ 0 := by
  refine (convexHull_min (t:={z | orient p q z ≤ 0}) (fun y hy => h0 y hy) ?_) hx
  intro y hy z hz u v hu hv hs
  change orient p q y ≤ 0 at hy
  change orient p q z ≤ 0 at hz
  change orient p q (u • y + v • z) ≤ 0
  have he : orient p q (u • y + v • z) = u*orient p q y + v*orient p q z := by
    simp [orient,det]
    rw [show v = 1-u by linarith]
    ring
  exact he.le.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hy)
    (mul_nonpos_of_nonneg_of_nonpos hv hz))

theorem Cell.across (g : Regular S h) (f : Cell S h p q r)
    (hx : x ∈ convexHull ℝ (↑S : Set ℂ)) (hn : orient p q x < 0) :
    ∃ y, Cell S h q p y ∧ loss h q p y x < loss h p q r x := by
  have hd : ∃ y, Cell S h q p y := by
    by_contra h'
    have := hull_left (f.edge.symm.boundary.mp h') hx
    rw [reverse] at this
    linarith
  obtain ⟨y,d⟩ := hd
  obtain ⟨u,_,hp,hy⟩ := d.witness
  have hr : 0 < loss h q p y r := by
    refine lt_of_le_of_ne (d.above f.third) ?_
    intro hh
    rcases d.contact g f.third hh.symm with e|e|e
    · exact f.cycle.edge.ne e.symm
    · exact f.cycle.cycle.edge.ne e
    have := d.pos
    rw [← e,reverse] at this
    linarith [f.pos]
  have hh := f.bary d x
  rw [d.loss_eq hp hy p,d.loss_eq hp hy q,hp,slack_self,mul_zero,mul_zero,zero_add,zero_add] at hh
  refine ⟨y,d,?_⟩
  exact sub_neg.mp (neg_of_mul_neg_right (hh.trans_lt (mul_neg_of_neg_of_pos hn hr)) f.pos.le)

end GroemerDisks.Plane.Net
end

