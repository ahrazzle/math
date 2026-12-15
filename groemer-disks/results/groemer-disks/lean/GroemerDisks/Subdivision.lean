module
public import GroemerDisks.Universal
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def fee (e : Arc) := cross e / 2 + ‖vec e‖
def total (l : List Arc) := (l.map fee).sum

theorem total_append (l m : List Arc) : total (l++m) = total l+total m := by
  simp [total]

theorem total_rim (S : Finset ℂ) : objective S = total (rim S)+π := by
  have sum (l : List Arc) : total l = (l.map cross).sum/2 + perimeter (l.map vec) := by
    induction l with
    | nil => simp [total,perimeter]
    | cons a l ih =>
      simp only [total,perimeter,List.map_cons,List.sum_cons,fee] at ih ⊢
      linarith
  rw [sum]; rfl

theorem aligned_norm {t : ℝ} (he : side t q=side t p) (hl : along t p < along t q) :
    ‖q-p‖=along t q-along t p := by
  have hh := aligned_dot he q
  rw [dot_norm] at hh
  nlinarith [norm_nonneg (q-p),sub_pos.mpr hl]

def ahead (S : Finset ℂ) (t : ℝ) (p : ℂ) :=
  S.filter fun y => side t y=side t p ∧ along t p < along t y

theorem subdivide {t : ℝ} {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S)
    (he : side t q=side t p) (hl : along t p < along t q)
    (hs : ∀ x ∈ S, side t p ≤ side t x) :
    ∃ l : List Arc, Route p l q ∧ l ⊆ rim S ∧ total l=fee (p,q) := by
  obtain ⟨y,hy,hm⟩ := (ahead S t p).exists_min_image (along t)
    ⟨q,mem_filter.mpr ⟨hq,he,hl⟩⟩
  have hb := hm q (mem_filter.mpr ⟨hq,he,hl⟩)
  obtain ⟨hy,hy0,hy1⟩ := mem_filter.mp hy
  have pos := sub_pos.mpr hy1
  have hr : (p,y) ∈ rim S := by
    apply mem_rim.mpr
    refine ⟨hp,hy,fun h => hy1.ne (congrArg _ h),?_,?_⟩
    · intro x hx
      rw [aligned_det hy0]
      exact mul_nonneg pos.le (sub_nonneg.mpr (hs x hx))
    intro x hx hh
    rw [aligned_det hy0] at hh
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left pos.ne')
    rw [aligned_dot hy0,aligned_dot hy0]
    rcases le_or_gt (along t x) (along t p) with h|h
    · exact .inl (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr h))
    exact .inr (mul_le_mul_of_nonneg_left (sub_le_sub
      (hm x (mem_filter.mpr ⟨hx,eq,h⟩)) le_rfl) pos.le)
  rcases hb.eq_or_lt with h|h
  · have eq := coord_eq _ h (hy0.trans he.symm)
    subst y
    exact ⟨[(p,q)],⟨rfl,rfl⟩,by simp [List.subset_def,hr],by simp [total]⟩
  have he' := he.trans hy0.symm
  have hs' : ∀ x ∈ S, side t y ≤ side t x := fun x hx => hy0.trans_le (hs _ hx)
  have shrink : (ahead S t y).card < (ahead S t p).card := by
    apply card_lt_card
    constructor
    · intro x hx
      obtain ⟨hx,hz,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,hz.trans hy0,hy1.trans hx'⟩
    intro he
    exact lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨hy,hy0,hy1⟩))).2.2
  obtain ⟨l,ht,sub,hc⟩ := subdivide hy hq he' h hs'
  refine ⟨(p,y)::l,⟨rfl,ht⟩,List.cons_subset.mpr ⟨hr,sub⟩,?_⟩
  change fee (p,y)+total l=_
  rw [hc]
  have ho := aligned_det hy0 q
  rw [he,sub_self,mul_zero] at ho
  simp only [fee,cross,vec,aligned_norm hy0 hy1,aligned_norm he' h,aligned_norm he hl]
  simp only [orient,det,Complex.sub_re,Complex.sub_im] at ho ⊢
  linarith
termination_by (ahead S t p).card
decreasing_by exact shrink

theorem elementary_chain (hp : p ∈ S) (hq : q ∈ S) (hh : ∀ x ∈ S, 0 ≤ orient p q x) :
    ∃ l : List Arc, Route p l q ∧ l ⊆ rim S ∧ total l=fee (p,q) := by
  by_cases he : p=q
  · subst q
    exact ⟨[],rfl,by simp,by simp [total,fee,cross,vec,det,mul_comm]⟩
  let e : Arc := (p,q)
  have pos : 0 < ‖vec e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
  have hz := bearing_det e q p
  change det (q-p) (q-p)=_ at hz
  rw [show det (q-p) (q-p)=0 by unfold det; ring] at hz
  have hu := len_pos he
  change 0 < dot (vec e) (q-p) at hu
  rw [bearing_dot] at hu
  apply subdivide hp hq (sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left pos.ne'))
    (sub_pos.mp (pos_of_mul_pos_right hu pos.le))
  intro x hx
  have h : 0 ≤ det (vec e) (x-p) := hh x hx
  rw [bearing_det] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h pos)

end GroemerDisks.Plane.Net
end

