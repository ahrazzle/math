module
public import GroemerDisks.Inverse
public import GroemerDisks.Sector

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Corner
open Real
set_option maxHeartbeats 3000000

/-- The 122-point frame with a single site removed. Axial coordinates
(i,j) stand for the point (2i+j, sqrt(3) j). -/
def full : Frame := ⟨12,13,9,5,by decide,by decide,by decide,by decide⟩
def points : Finset ℂ := (full.lattice.erase (0,9)).image site
def start := pt 0 10
def rest := [pt 1 8,pt 9 0,pt 12 0,pt 12 8,pt 7 13,pt 0 13,start]
def corners : Set ℂ := {z | z ∈ rest}
def region : Set ℂ := {z | ∃ x y : ℝ, z=pt x y ∧ 0 ≤ x ∧ x ≤ 12 ∧
  0 ≤ y ∧ y ≤ 13 ∧ 9 ≤ x+y ∧ x+y ≤ 20 ∧ 10 ≤ 2*x+y}

theorem size : points.card=121 := by
  have h := full.count
  have hc : full.lattice.card=122 := by
    rw [show full.p=12 from rfl, show full.q=13 from rfl,
      show full.l=9 from rfl, show full.h=5 from rfl] at h
    omega
  have ha : (0,9) ∈ full.lattice := (full.membership _).mpr (by decide)
  rw [points,Finset.card_image_of_injective _ site_inj,Finset.card_erase_of_mem ha,hc]

theorem spacing : separated points := by
  have h : points ⊆ full.centers :=
    Finset.image_mono site (Finset.erase_subset _ _)
  exact fun a ha b hb => full.separation a (h ha) b (h hb)

theorem convex : Convex ℝ region := by
  rintro _ ⟨x,y,rfl,hx,hp,hy,hq,hl,hh,hk⟩ _ ⟨u,v,rfl,hu,hr,hv,hs,ht,hw,hj⟩ a b ha hb he
  refine ⟨_,_,pt_mix _ _ _ _ _ _,add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hu),?_,
    add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hv),?_,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hr hb]
  · linarith [mul_le_mul_of_nonneg_left hq ha,mul_le_mul_of_nonneg_left hs hb]
  · linarith [mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_left ht hb]
  · linarith [mul_le_mul_of_nonneg_left hh ha,mul_le_mul_of_nonneg_left hw hb]
  linarith [mul_le_mul_of_nonneg_left hk ha,mul_le_mul_of_nonneg_left hj hb]

theorem contains : (↑points : Set ℂ) ⊆ region := by
  intro z hz
  obtain ⟨⟨x,y⟩,ha,rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.mem_erase,full.membership] at ha
  change (x,y) ≠ ((0,9) : ℕ × ℕ) ∧ x ≤ 12 ∧ y ≤ 13 ∧ 9 ≤ x+y ∧ x+y+5 ≤ 12+13 at ha
  have hh : 10 ≤ 2*x+y := by
    by_contra! ht
    exact ha.1 (Prod.ext (by simp;omega) (by simp;omega))
  exact ⟨x,y,rfl,by positivity,by exact_mod_cast ha.2.1,by positivity,by exact_mod_cast ha.2.2.1,
    by exact_mod_cast ha.2.2.2.1,by exact_mod_cast (show x+y ≤ 20 by omega),by exact_mod_cast hh⟩

theorem vertices : corners ⊆ (↑points : Set ℂ) := by
  intro z hz
  simp only [corners,Set.mem_ofPred_eq,rest,start,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Finset.mem_image.mpr ⟨(1,8),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  · exact Finset.mem_image.mpr ⟨(9,0),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  · exact Finset.mem_image.mpr ⟨(12,0),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  · exact Finset.mem_image.mpr ⟨(12,8),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  · exact Finset.mem_image.mpr ⟨(7,13),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  · exact Finset.mem_image.mpr ⟨(0,13),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  exact Finset.mem_image.mpr ⟨(0,10),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩

theorem fills : region ⊆ convexHull ℝ corners := by
  have H := convex_convexHull ℝ corners
  have c := subset_convexHull ℝ corners
  have h1 : pt 0 10 ∈ convexHull ℝ corners := c (by simp [corners,rest,start])
  have h2 : pt 1 8 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  have h3 : pt 9 0 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  have h4 : pt 12 0 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  have h5 : pt 12 8 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  have h6 : pt 7 13 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  have h7 : pt 0 13 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  rintro _ ⟨x,y,rfl,hx,hp,hy,hq,hl,hh,hk⟩
  have hu : pt x (min 13 (20-x)) ∈ convexHull ℝ corners := by
    rcases le_total x 7 with h|h
    · rw [min_eq_left (by linarith : 13 ≤ 20-x)]
      exact mix_horizontal H h7 h6 hx h
    rw [min_eq_right (by linarith : 20-x ≤ 13)]
    exact mix_diagonal H h6 h5 h hp (by ring) (by ring)
  have hy' : y ≤ min 13 (20-x) := le_min hq (by linarith)
  rcases le_total x 1 with h|h
  · have hlow := H h1 h2 (sub_nonneg.mpr h) hx (by ring)
    rw [pt_mix,show (1-x)*0+x*1=x by ring] at hlow
    exact mix_vertical H hlow hu (by linarith) hy'
  rcases le_total x 9 with h'|h'
  · have hlow : pt x (9-x) ∈ convexHull ℝ corners :=
      mix_diagonal H h2 h3 h h' (by ring) (by ring)
    exact mix_vertical H hlow hu (by linarith) hy'
  exact mix_vertical H (mix_horizontal H h3 h4 h' hp) hu hy hy'

theorem hull :
    convexHull ℝ (↑points : Set ℂ)=region ∧ convexHull ℝ corners=region := by
  have h1 := convexHull_min contains convex
  have h2 := convexHull_mono (𝕜:=ℝ) vertices
  exact ⟨Set.Subset.antisymm h1 (fills.trans h2),
    Set.Subset.antisymm (h2.trans h1) fills⟩

theorem area : shoelace start rest/2=205*√3 := by
  simp only [shoelace,start,rest,det,pt]
  ring

theorem boundary : perimeter (steps start rest)=68+2*√3 := by
  have length (x y u v r : ℝ) (hr : 0 ≤ r)
      (he : (x-u)^2+(x-u)*(y-v)+(y-v)^2=r^2) :
      ‖pt x y - pt u v‖=2*r := by
    have h := metric x y u v
    rw [dist_eq_norm,he] at h
    nlinarith [norm_nonneg (pt x y-pt u v)]
  simp only [perimeter,start,rest,steps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [length _ _ _ _ (√3) (by positivity) (by rw [rt3_sq];ring),
      length _ _ _ _ 8 (by norm_num) (by ring),length _ _ _ _ 3 (by norm_num) (by ring),
      length _ _ _ _ 8 (by norm_num) (by ring),length _ _ _ _ 5 (by norm_num) (by ring),
      length _ _ _ _ 7 (by norm_num) (by ring),length _ _ _ _ 3 (by norm_num) (by ring)]
  ring

def cost (z : ℂ) (zs : List ℂ) (ρ : ℝ) :=
  shoelace z zs/2 + ρ*perimeter (steps z zs) + π*ρ^2

theorem gap (ρ : ℝ) :
    cost start rest ρ - cost firstFrame.start firstFrame.rest ρ =
      (ρ-critical)*(2*√3-6) := by
  unfold cost critical
  rw [area,boundary,firstFrame.area_formula,firstFrame.perimeter_formula,first_count.2]
  norm_num [firstFrame]
  linarith [rt3_sq]

/-- Explicit competitors at 121. The seven-edge hull ties precisely at
the critical value and wins against the indicated frame thereafter. -/
theorem transition :
    points.card=121 ∧ separated points ∧ convexHull ℝ (↑points : Set ℂ)=region ∧
    convexHull ℝ corners=region ∧ firstFrame.realizes 121 37 ∧
    (∀ ρ, cost start rest ρ = cost firstFrame.start firstFrame.rest ρ ↔ ρ=critical) ∧
    ∀ ρ, cost start rest ρ < cost firstFrame.start firstFrame.rest ρ ↔ critical < ρ := by
  have h : 2*√3-6 < 0 := by linarith [rt3_bounds.2]
  refine ⟨size,spacing,hull.1,hull.2,first_realized,fun ρ => ?_,fun ρ => ?_⟩
  · rw [← sub_eq_zero,gap,mul_eq_zero]
    simp [h.ne,sub_eq_zero]
  rw [← sub_neg,gap,mul_neg_iff]
  simp [h,not_lt_of_ge h.le,sub_pos]

end GroemerDisks.Plane.Corner
end
