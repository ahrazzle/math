module
public import GroemerDisks.Plane

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

def edge (z : ℂ) : Ray := ⟨scale*z.arg,‖z‖⟩
def matchesRay (z : ℂ) (a : Ray) := ∃ k : ℤ, a=(edge z).lift k

theorem edge_matches (z : ℂ) : matchesRay z (edge z) := ⟨0,by simp [Ray.lift,edge]⟩

theorem ray_of_angle {a : ℝ} {z : ℂ} (h : (a : Angle)=z.arg) :
    matchesRay z ⟨scale*a,‖z‖⟩ := by
  have ha : ((a-z.arg : ℝ) : Angle)=0 := by rw [Angle.coe_sub,h,sub_self]
  obtain ⟨k,hk⟩ := Angle.coe_eq_zero_iff.mp ha
  rw [zsmul_eq_mul] at hk
  refine ⟨k,?_⟩
  simp only [edge,Ray.lift,Ray.mk.injEq,and_true]
  rw [show a=z.arg+k*(2*π) by linarith]
  linarith [congrArg (· * (k:ℝ)) scale_pi]

theorem matchesRay.len {a : Ray} {z : ℂ} (h : matchesRay z a) : a.len=‖z‖ := by
  obtain ⟨k,rfl⟩ := h
  rfl

theorem matchesRay.full {a : Ray} {z : ℂ} (h : matchesRay z a) (i : ℤ) :
    matchesRay z (a.lift i) := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨k+i,?_⟩
  simp only [Ray.lift,Ray.mk.injEq,and_true,Int.cast_add]
  ring

theorem matchesRay.back {a : Ray} {z : ℂ} (h : matchesRay z a) (hz : z ≠ 0) :
    matchesRay (-z) a.back := by
  have e := ray_of_angle (a:=z.arg+π) (z:=-z) (by rw [Angle.coe_add,Complex.arg_neg_coe_angle hz])
  obtain ⟨k,rfl⟩ := h
  convert e.full k using 1
  simp only [Ray.back,edge,Ray.lift,Ray.mk.injEq,norm_neg,and_true]
  linarith [scale_pi]

def Tri.boundary (t : Tri) := [t.u,t.v,t.w]

theorem Tri.aligned (t : Tri) : List.Forall₂ matchesRay t.boundary t.tile.word := by
  rw [boundary,t.word]
  have hu : t.u ≠ 0 := norm_pos_iff.mp (by linarith [t.su])
  have hv : t.v ≠ 0 := norm_pos_iff.mp (by linarith [t.sv])
  have hw : t.w ≠ 0 := norm_pos_iff.mp (by linarith [t.sw])
  refine .cons (edge_matches _) (.cons (ray_of_angle ?_) (.cons (ray_of_angle ?_) .nil))
  · rw [Angle.coe_add,turn_class hu hv]; abel
  rw [Angle.coe_add,Angle.coe_add,turn_class hu hv,turn_class hv hw]
  abel

theorem change_head {fs r s w z} (p : Paved fs (r::w)) (hr : matchesRay z r)
    (hs : matchesRay z s) : Paved fs (s::w) := by
  obtain ⟨i,rfl⟩ := hr
  obtain ⟨j,rfl⟩ := hs
  have heq : ((edge z).lift i).lift (j-i)=(edge z).lift j := by
    simp only [Ray.lift,Ray.mk.injEq,and_true,Int.cast_sub]
    ring
  simpa only [heq] using Paved.lift (j-i) p

theorem change_rays {fs u a b} (ha : List.Forall₂ matchesRay u a)
    (hb : List.Forall₂ matchesRay u b) {v} (p : Paved fs (a++v)) : Paved fs (b++v) := by
  induction ha generalizing b v with
  | nil => cases hb; exact p
  | @cons z r u a h ha ih =>
    cases hb with
    | @cons _ s _ b h' hb =>
      have hp : Paved fs (s::(a++v)) := change_head p h h'
      have hq : Paved fs ((a++v)++[s]) := Paved.cycle (u:=[s]) hp
      have ht := ih hb (v:=v++[s]) (by rw [← List.append_assoc]; exact hq)
      rw [← List.append_assoc] at ht
      exact Paved.cycle (u:=b++v) (v:=[s]) ht

theorem rehead {fs u a b} (p : Paved fs a) (ha : List.Forall₂ matchesRay u a)
    (hb : List.Forall₂ matchesRay u b) : Paved fs b := by
  simpa using change_rays ha hb (v:=[]) (by simpa using p)

theorem edge_all (w : List ℂ) : List.Forall₂ matchesRay w (w.map edge) := by
  induction w with
  | nil => exact .nil
  | cons z l ih => exact .cons (edge_matches z) ih

/-- Boundary incidence in actual vectors. Equal vectors at unrelated
locations are allowed. All bounded faces are supplied by coordinates. -/
inductive Assembly : List Tri → List ℂ → Prop
  | empty : Assembly [] []
  | pair (z : ℂ) (h : 2 ≤ ‖z‖) : Assembly [] [z,-z]
  | cell (t : Tri) : Assembly [t] t.boundary
  | join {ts us a b} : Assembly ts a → Assembly us b → Assembly (ts++us) (a++b)
  | cycle {ts a b} : Assembly ts (a++b) → Assembly ts (b++a)
  | erase {ts w z} (h : z ≠ 0) : Assembly ts (z::(-z)::w) → Assembly ts w
  | order {ts us w} : Assembly ts w → ts.Perm us → Assembly us w

theorem Assembly.toPaved {ts w} (p : Assembly ts w) :
    Paved (ts.map Tri.tile) (w.map edge) := by
  induction p with
  | empty => exact .empty
  | pair z h =>
    have hz : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hr := edge_matches z
    exact rehead (.pair (edge z) h) (.cons hr (.cons (hr.back hz) .nil)) (edge_all _)
  | cell t => exact rehead (.cell t.tile) t.aligned (edge_all _)
  | join _ _ ih jh => rw [List.map_append,List.map_append]; exact .join ih jh
  | cycle _ ih => rw [List.map_append] at ih ⊢; exact .cycle ih
  | @erase ts w z hz _ ih =>
    have hr := edge_matches z
    exact .erase (rehead ih (edge_all _) (.cons hr (.cons (hr.back hz) (edge_all _))))
  | order _ perm ih => exact .order ih (perm.map Tri.tile)

/-- Shoelace sum from edge vectors, twice the signed area for a closed walk. -/
def twice : List ℂ → ℝ
  | [] => 0
  | a::l => det a l.sum + twice l

def perimeter (w : List ℂ) := (w.map fun z => ‖z‖).sum

theorem lengths_agree {w a} (h : List.Forall₂ matchesRay w a) :
    border a=perimeter w := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [border,perimeter,List.map_cons,List.sum_cons,h.len] at ih ⊢
    rw [ih]

theorem det_add (u v w : ℂ) : det u (v+w) = det u v + det u w ∧
    det (u+v) w = det u w + det v w := by
  simp only [det,Complex.add_re,Complex.add_im]
  constructor <;> ring

theorem twice_join (u v : List ℂ) :
    twice (u++v)=twice u+twice v+det u.sum v.sum := by
  induction u with
  | nil => simp [twice,det]
  | cons a l ih =>
    rw [List.cons_append,twice,List.sum_append,(det_add _ _ _).1,ih,twice,List.sum_cons,
        (det_add _ _ _).2]
    ring

theorem twice_cycle (u v : List ℂ) (h : (u++v).sum=0) : twice (u++v)=twice (v++u) := by
  rw [List.sum_append] at h
  rw [twice_join,twice_join,← neg_eq_iff_add_eq_zero.mpr h]
  simp only [det,Complex.neg_re,Complex.neg_im]
  ring

theorem Tri.twice_boundary (t : Tri) : twice t.boundary=det t.u t.v := by
  have h : t.w= -(t.u+t.v) := by rw [← neg_eq_iff_add_eq_zero.mpr t.close]
  simp [boundary,twice,h,det]
  ring

def areas (ts : List Tri) := areaSum (ts.map Tri.face)

theorem Assembly.area {ts w} (p : Assembly ts w) :
    w.sum=0 ∧ twice w = 2*areas ts := by
  induction p with
  | empty => simp [twice,areas,areaSum]
  | pair z h => simp [twice,areas,areaSum,det]; ring
  | cell t =>
    constructor
    · simpa [Tri.boundary,← add_assoc] using t.close
    rw [t.twice_boundary]
    simp [areas,areaSum,t.area]
    ring
  | join _ _ ih jh =>
    rw [List.sum_append,twice_join,ih.1,jh.1,ih.2,jh.2]
    simp [det,areas,areaSum,mul_add]
  | @cycle ts a b _ ih =>
    rw [← twice_cycle a b ih.1]
    exact ⟨by simpa [add_comm,List.sum_append] using ih.1,ih.2⟩
  | @erase ts w z _ _ ih =>
    have h : w.sum=0 := by simpa only [List.sum_cons,← add_assoc,add_neg_cancel,zero_add] using ih.1
    refine ⟨h,?_⟩
    have hh := ih.2
    simp [twice,h,det] at hh
    linarith
  | order _ perm ih =>
    unfold areas areaSum
    rw [← ((perm.map Tri.face).map Face.area).sum_eq]
    exact ih

/-- Polygon edge differences from a given start. Returning to the start
is optional. The identity includes the translation term for open chains. -/
def steps (p : ℂ) : List ℂ → List ℂ
  | [] => []
  | q::l => (q-p)::steps q l

def shoelace (p : ℂ) : List ℂ → ℝ
  | [] => 0
  | q::l => det p q + shoelace q l

theorem shoelace_open (p : ℂ) (ps : List ℂ) :
    shoelace p ps = twice (steps p ps) + det p (steps p ps).sum := by
  induction ps generalizing p with
  | nil => simp [shoelace,twice,steps,det]
  | cons q qs ih =>
    rw [shoelace,ih,steps,twice,List.sum_cons]
    simp only [det,Complex.add_re,Complex.add_im,Complex.sub_im,Complex.sub_re]
    ring

theorem shoelace_closed {p : ℂ} {ps : List ℂ} (h : (steps p ps).sum=0) :
    shoelace p ps=twice (steps p ps) := by
  rw [shoelace_open,h]
  simp [det]

end GroemerDisks.Plane
end

