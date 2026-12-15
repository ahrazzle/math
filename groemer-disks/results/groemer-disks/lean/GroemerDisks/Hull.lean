module
public import GroemerDisks.Lattice
public import Mathlib.Analysis.Convex.Hull

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! The Euclidean convex hull of every frame of lattice centers is the
intersection of the six corresponding axial closed half-planes. -/

theorem pt_mix (x y u v a b : ℝ) :
    a • pt x y + b • pt u v = pt (a*x+b*u) (a*y+b*v) := by
  apply Complex.ext <;> simp [pt] <;> ring

theorem between_mix {x y z : ℝ} (h : x ≤ y) (k : y ≤ z) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ a*x+b*z=y := by
  rcases (h.trans k).eq_or_lt with he|ht
  · exact ⟨1,0,by norm_num,by norm_num,by ring,by linarith⟩
  have hz := sub_pos.mpr ht
  refine ⟨(z-y)/(z-x),(y-x)/(z-x),div_nonneg (sub_nonneg.mpr k) hz.le,
    div_nonneg (sub_nonneg.mpr h) hz.le,?_,?_⟩ <;> field_simp <;> ring

theorem mix_vertical {S : Set ℂ} (h : Convex ℝ S) {x y z v : ℝ}
    (ha : pt v x ∈ S) (hb : pt v z ∈ S) (hy : x ≤ y) (hz : y ≤ z) : pt v y ∈ S := by
  obtain ⟨a,b,ha',hb',hs,he⟩ := between_mix hy hz
  have ht := h ha hb ha' hb' hs
  rw [pt_mix,he,← add_mul,hs,one_mul] at ht
  exact ht

theorem mix_horizontal {S : Set ℂ} (h : Convex ℝ S) {x y z v : ℝ}
    (ha : pt x v ∈ S) (hb : pt z v ∈ S) (hy : x ≤ y) (hz : y ≤ z) : pt y v ∈ S := by
  obtain ⟨a,b,ha',hb',hs,he⟩ := between_mix hy hz
  have ht := h ha hb ha' hb' hs
  rw [pt_mix,he,← add_mul,hs,one_mul] at ht
  exact ht

theorem mix_diagonal {S : Set ℂ} (h : Convex ℝ S) {x y z u v w : ℝ}
    (ha : pt x u ∈ S) (hb : pt z w ∈ S) (hy : x ≤ y) (hz : y ≤ z)
    (h1 : x+u=y+v) (h2 : z+w=y+v) : pt y v ∈ S := by
  obtain ⟨a,b,ha',hb',hs,he⟩ := between_mix hy hz
  have ht := h ha hb ha' hb' hs
  have hv : a*u+b*w=v := by
    linarith [congrArg (a * ·) h1,congrArg (b * ·) h2,congrArg (· * (y+v)) hs]
  rw [pt_mix,he,hv] at ht
  exact ht

namespace Frame
variable (f : Frame)

def start := pt 0 f.l
def rest := [pt f.l 0,pt f.p 0,pt f.p (f.q-f.h:ℝ),pt (f.p-f.h:ℝ) f.q,pt 0 f.q,f.start]
def corners : Set ℂ := {x | x ∈ f.rest}

def region : Set ℂ := {z | ∃ x y : ℝ, z=pt x y ∧
    0 ≤ x ∧ x ≤ f.p ∧ 0 ≤ y ∧ y ≤ f.q ∧ f.l ≤ x+y ∧ x+y+f.h ≤ (f.p:ℝ)+f.q}

theorem region_convex : Convex ℝ f.region := by
  rintro _ ⟨x,y,rfl,hx,hp,hy,hq,hl,hh⟩ _ ⟨u,v,rfl,hu,hr,hv,hs,ht,hw⟩ a b ha hb he
  refine ⟨_,_,pt_mix _ _ _ _ _ _,add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hu),?_,
    add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hv),?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hr hb,
      congrArg (· * (f.p:ℝ)) he]
  · linarith [mul_le_mul_of_nonneg_left hq ha,mul_le_mul_of_nonneg_left hs hb,
      congrArg (· * (f.q:ℝ)) he]
  · linarith [mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_left ht hb,
      congrArg (· * (f.l:ℝ)) he]
  linarith [mul_le_mul_of_nonneg_left hh ha,mul_le_mul_of_nonneg_left hw hb,
    congrArg (· * ((f.p:ℝ)+f.q-f.h)) he]

theorem centers_region : (↑f.centers : Set ℂ) ⊆ f.region := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨h1,h2,h3,h4⟩ := (f.membership _).mp ha
  exact ⟨a.1,a.2,rfl,by positivity,by exact_mod_cast h1,by positivity,by exact_mod_cast h2,
    by exact_mod_cast h3,by exact_mod_cast h4⟩

theorem corners_centers : f.corners ⊆ (↑f.centers : Set ℂ) := by
  have hl := f.lp
  have hm := f.lq
  have ht := f.hp
  have hr := f.hq
  intro z hz
  simp only [corners,Set.mem_ofPred_eq,rest,start,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Finset.mem_image.mpr ⟨(f.l,0),(f.membership _).mpr (by simp; omega),by simp [site]⟩
  · exact Finset.mem_image.mpr ⟨(f.p,0),(f.membership _).mpr (by simp; omega),by simp [site]⟩
  · exact Finset.mem_image.mpr ⟨(f.p,f.q-f.h),(f.membership _).mpr (by simp; omega),
      by simp [site,Nat.cast_sub hr]⟩
  · exact Finset.mem_image.mpr ⟨(f.p-f.h,f.q),(f.membership _).mpr (by simp; omega),
      by simp [site,Nat.cast_sub ht]⟩
  · exact Finset.mem_image.mpr ⟨(0,f.q),(f.membership _).mpr (by simp; omega),by simp [site]⟩
  exact Finset.mem_image.mpr ⟨(0,f.l),(f.membership _).mpr (by simp; omega),by simp [site]⟩

theorem region_inside : f.region ⊆ convexHull ℝ f.corners := by
  have H := convex_convexHull ℝ f.corners
  have c := subset_convexHull ℝ f.corners
  have h1 : pt 0 f.l ∈ convexHull ℝ f.corners := c (by simp [corners,rest,start])
  have h2 : pt f.l 0 ∈ convexHull ℝ f.corners := c (by simp [corners,rest])
  have h3 : pt f.p 0 ∈ convexHull ℝ f.corners := c (by simp [corners,rest])
  have h4 : pt f.p (f.q-f.h:ℝ) ∈ convexHull ℝ f.corners := c (by simp [corners,rest])
  have h5 : pt (f.p-f.h:ℝ) f.q ∈ convexHull ℝ f.corners := c (by simp [corners,rest])
  have h6 : pt 0 f.q ∈ convexHull ℝ f.corners := c (by simp [corners,rest])
  rintro _ ⟨x,y,rfl,hx,hp,hy,hq,hl,hh⟩
  have hl' : pt x (max 0 (f.l-x)) ∈ convexHull ℝ f.corners := by
    rcases le_total x (f.l:ℝ) with h|h
    · rw [max_eq_right (sub_nonneg.mpr h)]
      exact mix_diagonal H h1 h2 hx h (by ring) (by ring)
    rw [max_eq_left (sub_nonpos.mpr h)]
    exact mix_horizontal H h2 h3 h hp
  have hu' : pt x (min (f.q:ℝ) (f.p+f.q-f.h-x)) ∈ convexHull ℝ f.corners := by
    rcases le_total x (f.p-f.h:ℝ) with h|h
    · rw [min_eq_left (by linarith : (f.q:ℝ) ≤ f.p+f.q-f.h-x)]
      exact mix_horizontal H h6 h5 hx h
    rw [min_eq_right (by linarith : (f.p:ℝ)+f.q-f.h-x ≤ f.q)]
    exact mix_diagonal H h5 h4 h hp (by ring) (by ring)
  exact mix_vertical H hl' hu' (max_le hy (by linarith)) (le_min hq (by linarith))

theorem hull :
    convexHull ℝ (↑f.centers : Set ℂ)=f.region ∧ convexHull ℝ f.corners=f.region := by
  have h1 := convexHull_min f.centers_region f.region_convex
  have h2 := convexHull_mono (𝕜:=ℝ) f.corners_centers
  exact ⟨Set.Subset.antisymm h1 (f.region_inside.trans h2),
    Set.Subset.antisymm (h2.trans h1) f.region_inside⟩

end Frame

end GroemerDisks.Plane
end

