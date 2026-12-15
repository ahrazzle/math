module
public import GroemerDisks.Tiles
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {x a b c : ℂ}

theorem Cell.front (f : Cell S h p q r) (d : Cell S h a b c) (hx : covers p q r x) :
    loss h p q r x ≤ loss h a b c x := by
  have ht : 0 ≤ orient p q r * (loss h a b c x - loss h p q r x) := by
    rw [f.bary d]
    exact add_nonneg (add_nonneg (mul_nonneg hx.2.1 (d.above f.first))
      (mul_nonneg hx.2.2 (d.above f.second))) (mul_nonneg hx.1 (d.above f.third))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht f.pos)

theorem Cell.share (g : Regular S h) (f : Cell S h p q r) (d : Cell S h a b c)
    (hx : covers p q r x) (hy : covers a b c x) (ht : 0 < orient q r x) :
    p ∈ corners3 a b c := by
  have hb := f.bary d x
  rw [le_antisymm (d.front f hy) (f.front d hx),sub_self,mul_zero] at hb
  apply d.contact g f.first
  by_contra ne
  have hp := mul_pos ht ((d.above f.first).lt_of_ne (Ne.symm ne))
  linarith [mul_nonneg hx.2.2 (d.above f.second),mul_nonneg hx.1 (d.above f.third)]

theorem Cell.intersection (g : Regular S h) (f : Cell S h p q r) (d : Cell S h a b c) :
    convexHull ℝ (corners3 p q r) ∩ convexHull ℝ (corners3 a b c) =
      convexHull ℝ (corners3 p q r ∩ corners3 a b c) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hx,hy⟩
  have hw := covers.of_hull f hx
  have hv := covers.of_hull d hy
  exact hw.convex f (fun t => ⟨by simp [corners3],f.share g d hw hv t⟩)
    (fun t => ⟨by simp [corners3],f.cycle.share g d hw.cycle hv t⟩)
    (fun t => ⟨by simp [corners3],f.cycle.cycle.share g d hw.cycle.cycle hv t⟩)

theorem Cell.no_extra (g : Regular S h) (f : Cell S h p q r) (hx : x ∈ S)
    (hy : x ∈ convexHull ℝ (corners3 p q r)) : x ∈ corners3 p q r := by
  have hz := covers.of_hull f hy
  have ht : orient q r x + orient r p x + orient p q x = orient p q r := by
    simp only [orient,det,Complex.sub_re,Complex.sub_im]; ring
  have hn (y : ℂ) (hh : y ∈ S) : 0 ≤ slack h x x y := by
    rcases eq_or_ne y x with rfl|e
    · simp
    exact (g.strict x hx y hh e).le
  apply f.contact g hx
  apply le_antisymm _ (f.above hx)
  apply div_nonpos_of_nonpos_of_nonneg _ f.pos.le
  rw [gap_slack _ _ _ _ _ x,show orient p x r = orient r p x from rotate _ _ _]
  simp only [slack_move h x p,slack_self]
  linarith only [congrArg (· * slack h x x p) ht,mul_nonneg hz.2.1 (hn _ f.first),
    mul_nonneg hz.2.2 (hn _ f.second),mul_nonneg hz.1 (hn _ f.third)]

theorem cell_cover (g : Regular S h) (f : Cell S h p q r)
    (hx : x ∈ convexHull ℝ (↑S : Set ℂ)) :
    ∃ a b c, Cell S h a b c ∧ x ∈ convexHull ℝ (corners3 a b c) := by
  let W := (S ×ˢ S ×ˢ S).filter (fun e => Cell S h e.1 e.2.1 e.2.2)
  have mem {u v z : ℂ} (d : Cell S h u v z) : (u,v,z) ∈ W :=
    mem_filter.mpr ⟨mem_product.mpr ⟨d.first,mem_product.mpr ⟨d.second,d.third⟩⟩,d⟩
  obtain ⟨⟨a,b,c⟩,ha,hmin⟩ := W.exists_min_image
    (fun e => loss h e.1 e.2.1 e.2.2 x) ⟨_,mem f⟩
  have d : Cell S h a b c := (mem_filter.mp ha).2
  have hl {u v z : ℂ} (j : Cell S h u v z) (he : loss h u v z x = loss h a b c x) :
      0 ≤ orient u v x := by
    by_contra! h0
    obtain ⟨y,i,hi⟩ := j.across g hx h0
    rw [he] at hi
    exact hi.not_ge (hmin (v,u,y) (mem i))
  have cov : covers a b c x := ⟨hl d rfl,hl d.cycle (d.loss_cycle x),
    hl d.cycle.cycle ((d.cycle.loss_cycle x).trans (d.loss_cycle x))⟩
  exact ⟨a,b,c,d,cov.convex d (by simp [corners3]) (by simp [corners3]) (by simp [corners3])⟩

end GroemerDisks.Plane.Net
end

