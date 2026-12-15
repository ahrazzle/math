module
public import GroemerDisks.Panels
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

/-- A directed supporting segment with no site in its relative interior.
On a line this condition counts every elementary interval in both directions. -/
structure HullSide (S : Finset ℂ) (p q : ℂ) : Prop where
  left : p ∈ S
  right : q ∈ S
  ne : p ≠ q
  side : ∀ x ∈ S, 0 ≤ orient p q x
  short : ∀ x ∈ S, orient p q x=0 →
    dot (q-p) (x-p) ≤ 0 ∨ dot (q-p) (q-p) ≤ dot (q-p) (x-p)

def rim (S : Finset ℂ) : List Arc := by
  classical
  exact ((S ×ˢ S).filter fun e => HullSide S e.1 e.2).toList

@[simp] theorem mem_rim : (p,q) ∈ rim S ↔ HullSide S p q := by
  classical
  simp only [rim,mem_toList,mem_filter,mem_product]
  exact ⟨And.right,fun a => ⟨⟨a.left,a.right⟩,a⟩⟩

theorem rim_simple (S : Finset ℂ) : (rim S).Nodup := nodup_toList _

theorem len_pos (hn : p ≠ q) : 0 < dot (q-p) (q-p) := by
  rw [dot_norm]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))

theorem line_slack (h : Height) (p q x c z : ℂ) (ho : orient p q x=0) :
    dot (q-p) (q-p) * slack h p c x =
      dot (q-p) (q-p) * slack h p z x +
        dot (q-p) (x-p)*(slack h p c q - slack h p z q) := by
  simp only [orient,slack,dot,det] at ho ⊢
  linear_combination (-2*((q-p).re*(c.im-z.im)-(q-p).im*(c.re-z.re)))*ho

theorem Link.short (g : Regular S h) (a : Link S h p q)
    (x : ℂ) (hx : x ∈ S) (ho : orient p q x=0) :
    dot (q-p) (x-p) ≤ 0 ∨ dot (q-p) (q-p) ≤ dot (q-p) (x-p) := by
  by_contra! hn
  have xp : x ≠ p := by rintro rfl; simp [dot] at hn
  have xq : x ≠ q := by rintro rfl; exact lt_irrefl _ hn.2
  obtain ⟨c,hc,he⟩ := a.witness
  have hh := line_slack h p q x c x ho
  rw [he,slack_move h x p x x,slack_move h x p x q,slack_self] at hh
  linarith [mul_nonneg (len_pos a.ne).le (hc x hx),
    mul_pos hn.1 (g.strict _ hx _ a.right xq.symm),
    mul_pos (sub_pos.mpr hn.2) (g.strict _ hx _ a.left xp.symm)]

theorem HullSide.link (g : Regular S h) (a : HullSide S p q) : Link S h p q := by
  classical
  have hd := len_pos a.ne
  let c := shift p (q-p) (slack h p p q / dot (q-p) (q-p))
  have he : slack h p c q=0 := by
    rw [show c = _ from rfl,tilt,div_mul_cancel₀ _ hd.ne',sub_self]
  have line (x : ℂ) (hx : x ∈ S) (ho : orient p q x=0) : 0 ≤ slack h p c x := by
    apply nonneg_of_mul_nonneg_right _ hd
    rcases a.short x hx ho with hp|hq
    · rw [line_slack h p q x c p ho,he]
      exact add_nonneg (mul_nonneg hd.le (g.start a.left _ hx))
        (mul_nonneg_of_nonpos_of_nonpos hp (sub_nonpos.mpr (g.start a.left _ a.right)))
    rw [line_slack h p q x c q ho,he,slack_move h q p q x,slack_move h q p q q,slack_self]
    linarith [mul_nonneg hd.le (g.start a.right _ hx),
      mul_nonneg (sub_nonneg.mpr hq) (g.start a.right _ a.left)]
  refine ⟨a.left,a.right,a.ne,?_⟩
  let A := S.filter fun x => 0 < orient p q x
  by_cases hn : A.Nonempty
  · obtain ⟨r,_,hm⟩ := A.exists_min_image (fun x => slack h p c x / orient p q x) hn
    refine ⟨shift c (normal p q) (slack h p c r / orient p q r),?_,?_⟩
    · intro x hx
      rw [tilt,normal_dot]
      rcases (a.side _ hx).eq_or_lt with h0|h0
      · rw [← h0,mul_zero,sub_zero]
        exact line _ hx h0.symm
      exact sub_nonneg.mpr ((le_div_iff₀ h0).mp (hm _ (mem_filter.mpr ⟨hx,h0⟩)))
    rw [tilt,normal_dot,he]
    simp [orient,det,mul_comm]
  refine ⟨c,fun x hx => line x hx ?_,he⟩
  exact le_antisymm (le_of_not_gt fun hr => hn ⟨x,mem_filter.mpr ⟨hx,hr⟩⟩) (a.side _ hx)

theorem rim_iff (g : Regular S h) :
    (p,q) ∈ rim S ↔ Link S h p q ∧ ¬∃ r, Cell S h q p r := by
  rw [mem_rim]
  constructor
  · intro a
    refine ⟨a.link g,(a.link g).symm.boundary.mpr fun x hx => ?_⟩
    rw [reverse]; exact neg_nonpos.mpr (a.side _ hx)
  rintro ⟨a,b⟩
  refine ⟨a.left,a.right,a.ne,fun x hx => ?_,a.short g⟩
  have ht := a.symm.boundary.mp b x hx
  rw [reverse] at ht
  exact neg_nonpos.mp ht

end GroemerDisks.Plane.Net
end

