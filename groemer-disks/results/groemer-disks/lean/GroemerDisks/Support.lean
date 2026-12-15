module
public import GroemerDisks.Heights
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r x c : ℂ}

def Support (S : Finset ℂ) (h : Height) (p c : ℂ) :=
  ∀ x ∈ S, 0 ≤ slack h p c x

structure Link (S : Finset ℂ) (h : Height) (p q : ℂ) : Prop where
  left : p ∈ S
  right : q ∈ S
  ne : p ≠ q
  witness : ∃ c, Support S h p c ∧ slack h p c q = 0

structure Cell (S : Finset ℂ) (h : Height) (p q r : ℂ) : Prop where
  first : p ∈ S
  second : q ∈ S
  third : r ∈ S
  pos : 0 < orient p q r
  witness : ∃ c, Support S h p c ∧ slack h p c q = 0 ∧ slack h p c r = 0

theorem Support.rebase (a : Support S h p c) (b : slack h p c q = 0) :
    Support S h q c := by
  intro x hx
  rw [slack_move h p q,b,sub_zero]
  exact a x hx

theorem Link.symm (e : Link S h p q) : Link S h q p := by
  obtain ⟨c,a,b⟩ := e.witness
  exact ⟨e.right,e.left,e.ne.symm,c,a.rebase b,by rw [slack_move h p q,slack_self,b,sub_zero]⟩

theorem Cell.cycle (f : Cell S h p q r) : Cell S h q r p := by
  obtain ⟨c,a,b,d⟩ := f.witness
  refine ⟨f.second,f.third,f.first,by rw [rotate]; exact f.pos,c,a.rebase b,?_,?_⟩
  · rw [slack_move h p q,b,d,sub_zero]
  rw [slack_move h p q,b,slack_self,sub_zero]

theorem Cell.edge (f : Cell S h p q r) : Link S h p q := by
  obtain ⟨c,a,b,_⟩ := f.witness
  refine ⟨f.first,f.second,?_,c,a,b⟩
  have h0 := f.pos
  rintro rfl
  simp [orient,det] at h0

theorem Cell.gap_nonneg (f : Cell S h p q r) (hx : x ∈ S) :
    0 ≤ gap h p q r x := by
  obtain ⟨c,a,b,d⟩ := f.witness
  rw [gap_slack _ _ _ _ _ c,b,d,mul_zero,mul_zero,sub_zero,sub_zero]
  exact mul_nonneg f.pos.le (a x hx)

theorem gap_swap (h : Height) (p q r x : ℂ) :
    gap h p q r x = -gap h p q x r := by
  have hd : orient p x r = -orient p r x := by
    simp only [orient,det];ring
  rw [gap,gap,hd]
  ring

/-- Each directed edge sees at most one triangle on the left. -/
theorem Cell.unique (g : Regular S h) (f : Cell S h p q r) (a : Cell S h p q x) : r=x := by
  by_contra e
  have hh := g.generic _ f.first _ f.second _ f.third _ a.third f.pos
    a.cycle.cycle.edge.ne a.cycle.edge.ne.symm (Ne.symm e)
  have h1 := a.gap_nonneg f.third
  rw [gap_swap] at h1
  exact hh (le_antisymm (by linarith) (f.gap_nonneg a.third))

def shift (c d : ℂ) (t : ℝ) : ℂ := ⟨c.re+t*d.re/2, c.im+t*d.im/2⟩
def normal (p q : ℂ) : ℂ := ⟨-(q-p).im,(q-p).re⟩
theorem normal_dot (p q x : ℂ) : dot (normal p q) (x-p) = orient p q x := by
  simp only [dot,normal,orient,det]
  ring

theorem tilt (h : Height) (p c d x : ℂ) (t : ℝ) :
    slack h p (shift c d t) x = slack h p c x - t*dot d (x-p) := by
  simp only [slack,shift,dot]
  ring

/-- Tilt a supporting plane about its anchor until it makes first contact
with a site in the selected open half-plane. -/
theorem Support.pivot (a : Support S h p c) (d : ℂ)
    (hd : ∃ x ∈ S, 0 < dot d (x-p)) :
    ∃ t : ℝ, 0 ≤ t ∧ Support S h p (shift c d t) ∧
      ∃ x ∈ S, 0 < dot d (x-p) ∧ slack h p (shift c d t) x=0 := by
  classical
  let A := S.filter fun x => 0 < dot d (x-p)
  have hn : A.Nonempty := by
    obtain ⟨x,hx,ht⟩ := hd
    exact ⟨x,mem_filter.mpr ⟨hx,ht⟩⟩
  obtain ⟨r,hr,hm⟩ := A.exists_min_image (fun x => slack h p c x / dot d (x-p)) hn
  obtain ⟨hrs,hrd⟩ := mem_filter.mp hr
  have ht := div_nonneg (a _ hrs) hrd.le
  refine ⟨_,ht,?_,r,hrs,hrd,?_⟩
  · intro y hy
    rw [tilt,sub_nonneg]
    rcases le_or_gt (dot d (y-p)) 0 with h0|h0
    · exact (mul_nonpos_of_nonneg_of_nonpos ht h0).trans (a _ hy)
    exact (le_div_iff₀ h0).mp (hm _ (mem_filter.mpr ⟨hy,h0⟩))
  rw [tilt,div_mul_cancel₀ _ hrd.ne',sub_self]

theorem Regular.start (g : Regular S h) (hp : p ∈ S) : Support S h p p := by
  intro x hx
  rcases eq_or_ne x p with rfl|hn
  · exact (slack_self ..).ge
  exact (g.strict _ hp _ hx hn).le

theorem Regular.ascend (g : Regular S h) (hp : p ∈ S) (d : ℂ)
    (hd : ∃ x ∈ S, 0 < dot d (x-p)) :
    ∃ q, Link S h p q ∧ 0 < dot d (q-p) := by
  obtain ⟨t,_,hc,q,hq,h1,h2⟩ := (g.start hp).pivot d hd
  refine ⟨q,⟨hp,hq,?_,_,hc,h2⟩,h1⟩
  rintro rfl
  simp [dot] at h1

theorem Link.fill (e : Link S h p q) (hd : ∃ r ∈ S, 0 < orient p q r) :
    ∃ r, Cell S h p q r := by
  obtain ⟨c,a,b⟩ := e.witness
  obtain ⟨t,_,hc,r,hr,h1,h2⟩ := a.pivot (normal p q) (by simpa only [normal_dot])
  rw [normal_dot] at h1
  refine ⟨r,e.left,e.right,hr,h1,_,hc,?_,h2⟩
  rw [tilt,b,normal_dot]
  simp only [orient,det]
  ring

/-- With two points on an edge, every further site is forced to the
opposite weak half-plane if there is no left incident face. -/
theorem Link.boundary (e : Link S h p q) :
    (¬∃ r, Cell S h p q r) ↔ ∀ x ∈ S, orient p q x ≤ 0 := by
  constructor
  · exact fun hn x hx => le_of_not_gt fun hh => hn (e.fill ⟨x,hx,hh⟩)
  rintro hb ⟨r,f⟩
  exact f.pos.not_ge (hb _ f.third)

theorem through (p q r : ℂ) (h : Height) (hp : 0 < orient p q r) :
    ∃ c : ℂ, slack h p c q=0 ∧ slack h p c r=0 := by
  refine ⟨⟨((h q-h p)*(r-p).im-(h r-h p)*(q-p).im)/(2*orient p q r),
    ((h r-h p)*(q-p).re-(h q-h p)*(r-p).re)/(2*orient p q r)⟩,?_,?_⟩ <;>
    simp only [slack,dot] <;> field_simp <;> unfold orient det <;> ring

/-- The selected triangle has an empty circumdisk in the original metric. -/
theorem Cell.empty (g : Regular S h) (f : Cell S h p q r) :
    ∃ c : ℂ, dist c q=dist c p ∧ dist c r=dist c p ∧ ∀ x ∈ S, dist c p ≤ dist c x := by
  obtain ⟨c,a,b⟩ := through p q r parab f.pos
  refine ⟨c,?_,?_,?_⟩
  · rw [slack_sq] at a
    nlinarith [dist_nonneg (x:=c) (y:=p),dist_nonneg (x:=c) (y:=q)]
  · rw [slack_sq] at b
    nlinarith [dist_nonneg (x:=c) (y:=p),dist_nonneg (x:=c) (y:=r)]
  intro x hx
  have hh := g.preserve _ f.first _ f.second _ f.third _ hx (f.gap_nonneg hx)
  rw [gap_slack _ _ _ _ _ c,a,b,mul_zero,mul_zero,sub_zero,sub_zero] at hh
  have he := nonneg_of_mul_nonneg_right hh f.pos
  rw [slack_sq] at he
  nlinarith [dist_nonneg (x:=c) (y:=x),dist_nonneg (x:=c) (y:=p)]

end GroemerDisks.Plane.Net
end

