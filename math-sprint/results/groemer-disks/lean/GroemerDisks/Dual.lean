module
public import GroemerDisks.Snip

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Empty circumdisk tests in coordinates give the paired-cotangent
hypothesis. The circumcenter uses the initial vertex of a side as origin. -/

def dot (u v : ℂ) := u.re*v.re+u.im*v.im

theorem dot_cosine (u v : ℂ) : ‖u‖*‖v‖*cos (corner u v) = -dot u v := by
  have h := Complex.norm_mul_cos_arg (conj u * v)
  rw [norm_mul,Complex.norm_conj] at h
  rw [corner,cos_pi_sub,turn,mul_neg,h]
  simp [Complex.mul_re,dot]

theorem dot_norm (u : ℂ) : dot u u=‖u‖^2 := by
  rw [Complex.sq_norm]
  rfl

def test (c u : ℂ) := dot u u - 2*dot c u

theorem test_dist (c u : ℂ) : test c u = dist c u^2 - ‖c‖^2 := by
  rw [dist_eq_norm,← dot_norm,← dot_norm]
  simp only [test,dot,Complex.sub_re,Complex.sub_im]
  ring

structure Facet where
  u : ℂ
  v : ℂ
  w : ℂ
  close : u+v+w=0
  pos : 0 < det u v

namespace Facet
variable (a b : Facet)
def pair : Side := (‖a.u‖,corner a.v a.w)
def exposed := 0 ≤ -dot a.v a.w
def neighbors := b.u= -a.u ∧ ∃ c : ℂ, dist c a.u = ‖c‖ ∧ dist c (-a.w) = ‖c‖ ∧
    ‖c‖ ≤ dist c b.v

theorem positive : 0 < det a.v a.w := by rw [(det_cycle a.close).1]; exact a.pos

theorem bounds : 0 < corner a.v a.w ∧ corner a.v a.w < π :=
  ⟨corner_pos a.positive,by unfold corner; linarith [(turn_bounds a.positive).1]⟩

theorem prodpos : 0 < ‖a.v‖ * ‖a.w‖ := by
  apply mul_pos <;> rw [norm_pos_iff] <;> have h := a.positive <;> intro he <;>
    rw [he] at h <;> simp [det] at h

theorem edge_acute (h : a.exposed) : corner a.v a.w ≤ π/2 := by
  by_contra! hh
  have hc := cos_lt_cos_of_nonneg_of_le_pi (by positivity) a.bounds.2.le hh
  rw [cos_pi_div_two] at hc
  have ha := mul_neg_of_pos_of_neg a.prodpos hc
  rw [dot_cosine] at ha
  exact (not_lt.mpr h) ha

theorem circle_sign (h : a.neighbors b) :
    0 ≤ (-dot a.v a.w)*det b.v b.w+(-dot b.v b.w)*det a.v a.w := by
  obtain ⟨hb,c,h1,h2,h3⟩ := h
  have hx : test c a.u=0 := by rw [test_dist,h1,sub_self]
  have hy : test c (-a.w)=0 := by rw [test_dist,h2,sub_self]
  have hz : 0 ≤ test c b.v := by
    rw [test_dist]
    nlinarith [norm_nonneg c]
  have hv : a.v= -a.u - a.w := by
    have hs := a.close
    rw [add_assoc,← neg_eq_iff_add_eq_zero] at hs
    rw [hs]; abel
  have hw : b.w=a.u-b.v := by
    have hs := b.close
    rw [hb,← neg_eq_iff_add_eq_zero] at hs
    rw [← hs]; abel
  have id : (-dot a.v a.w)*det b.v b.w+(-dot b.v b.w)*det a.v a.w =
      test c b.v*det a.v a.w + test c (-a.w)*det b.v b.w +
        test c a.u * det b.v a.w := by
    rw [hv,hw]
    simp only [test,dot,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
    ring
  rw [id,hx,hy,zero_mul,zero_mul,add_zero,add_zero]
  exact mul_nonneg hz a.positive.le

theorem supplementary (h : a.neighbors b) : corner a.v a.w + corner b.v b.w ≤ π := by
  have hh : 0 ≤ sin (corner a.v a.w + corner b.v b.w) := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos a.prodpos b.prodpos)
    rw [sin_add]
    have he : (sin (corner a.v a.w)*cos (corner b.v b.w) +
        cos (corner a.v a.w)*sin (corner b.v b.w)) * (‖a.v‖*‖a.w‖*(‖b.v‖*‖b.w‖)) =
        (‖a.v‖*‖a.w‖*cos (corner a.v a.w))*(‖b.v‖*‖b.w‖*sin (corner b.v b.w)) +
        (‖b.v‖*‖b.w‖*cos (corner b.v b.w))*(‖a.v‖*‖a.w‖*sin (corner a.v a.w)) := by ring
    rw [mul_comm,he,dot_cosine,dot_cosine,det_sine,det_sine]
    exact a.circle_sign b h
  by_contra! hr
  have hg := sin_pos_of_pos_of_lt_pi
    (show 0 < (corner a.v a.w + corner b.v b.w)-π by linarith)
    (by linarith [a.bounds.2,b.bounds.2])
  rw [sin_sub_pi] at hg
  linarith

end Facet

def Tri.facets (t : Tri) : List Facet :=
  [⟨t.u,t.v,t.w,t.close,t.pos⟩,
   ⟨t.v,t.w,t.u,by rw [add_comm,← add_assoc,t.close],t.posvw⟩,
   ⟨t.w,t.u,t.v,by rw [add_assoc,add_comm,t.close],t.poswu⟩]

theorem Tri.sides_perm (t : Tri) : (t.facets.map Facet.pair).Perm t.face.sides := by
  have hx : t.face.x=t.X := rfl
  have hf : t.face.a=‖t.u‖ := t.lengths.1
  have h : t.facets.map Facet.pair = [(‖t.u‖,t.X),(‖t.v‖,t.Y),(‖t.w‖,t.Z)] := rfl
  rw [h,Face.sides,hx,hf,← t.lengths.2.1,← t.lengths.2.2]
  apply List.Perm.cons
  by_cases hh : t.Y ≤ t.Z
  · have he : t.face.y=t.Z := max_eq_right hh
    have hk : t.face.z=t.Y := min_eq_left hh
    have ht : t.tile.flip = true := by simp [tile,hh]
    simp only [ht,he,hk,↓reduceIte]
    exact .swap _ _ _
  have he : t.face.y=t.Y := max_eq_left (le_of_not_ge hh)
  have hk : t.face.z=t.Z := min_eq_right (le_of_not_ge hh)
  have ht : t.tile.flip = false := by simp [tile,hh]
  simp [ht,he,hk]

inductive Dual : List Facet → Prop
  | nil : Dual []
  | border {a : Facet} {ps} : a.exposed → Dual ps → Dual (a::ps)
  | across {a b : Facet} {ps} : a.neighbors b → Dual ps → Dual (a::b::ps)

theorem Dual.group {ps} (p : Dual ps) : EdgeGroups (ps.map Facet.pair) := by
  induction p with
  | nil => exact .empty
  | @border a _ h _ ih => exact .border a.bounds.1 (a.edge_acute h) ih
  | @across a b _ h _ ih =>
    have hb : ‖b.u‖=‖a.u‖ := by rw [h.1,norm_neg]
    simp only [List.map_cons,Facet.pair,hb]
    exact .inner a.bounds.1 b.bounds.1 (a.supplementary b h) ih

def LocalTest (ts : List Tri) := ∃ ps, Dual ps ∧ (ts.flatMap Tri.facets).Perm ps

theorem side_perm (ts : List Tri) :
    ((ts.flatMap Tri.facets).map Facet.pair).Perm ((ts.map Tri.face).flatMap Face.sides) := by
  induction ts with
  | nil => exact .nil
  | cons a ts ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_cons]
    exact a.sides_perm.append ih

theorem LocalTest.paired {ts} (h : LocalTest ts) : Paired (ts.map Tri.face) := by
  obtain ⟨ps,hp,he⟩ := h
  exact ⟨_,hp.group,(side_perm ts).symm.trans (he.map Facet.pair)⟩

end GroemerDisks.Plane
end

