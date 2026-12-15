module
public import GroemerDisks.Interior
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

open scoped Classical

def markAt (x z : ℂ) (t : ℝ) := if z=x then t else 0

def angleAt (x : ℂ) (a : Panel S h) :=
  markAt x a.p a.t.Y + markAt x a.q a.t.Z + markAt x a.r a.t.X

def headAt (x : ℂ) (e : Arc) : Angle :=
  if e.1=x then (vec e).arg else 0

theorem corner_class (u v : ℂ) (hu : 2 ≤ ‖u‖) (hv : 2 ≤ ‖v‖) :
    (corner u v : Angle) = ((-u).arg : Angle) - v.arg := by
  have hn : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hm : v ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [corner,Angle.coe_sub,turn_class hn hm,Complex.arg_neg_coe_angle hn]
  abel

theorem contribution (x p q r : ℂ) (hp : 2 ≤ ‖p-r‖) (hq : 2 ≤ ‖q-p‖) :
    (markAt x p (corner (p-r) (q-p)) : Angle) =
      headAt x (p,r) - headAt x (p,q) := by
  by_cases he : p=x
  · simp only [markAt,headAt,he,ite_true,vec]
    subst p
    rw [corner_class _ _ hp hq,neg_sub]
  simp [markAt,headAt,he]

theorem Panel.contribution (x : ℂ) (a : Panel S h) :
    (angleAt x a : Angle) + (a.arcs.map (headAt x)).sum =
      (a.arcs.map fun e => headAt x e.swap).sum := by
  have hu := a.t.su
  have hv := a.t.sv
  have hw := a.t.sw
  rw [a.ueq] at hu
  rw [a.veq] at hv
  rw [a.weq] at hw
  simp only [angleAt,Tri.X,Tri.Y,Tri.Z,a.ueq,a.veq,a.weq,Angle.coe_add,
    Net.contribution x _ _ _ hw hu,Net.contribution x _ _ _ hu hv,
    Net.contribution x _ _ _ hv hw,arcs,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Prod.swap_prod_mk]
  abel

theorem angle_class (x : ℂ) (ts : List (Panel S h)) :
    (((ts.map (angleAt x)).sum : ℝ) : Angle) + ((arcs ts).map (headAt x)).sum =
      ((arcs ts).map fun e => headAt x e.swap).sum := by
  induction ts with
  | nil => simp [arcs]
  | cons a l ih =>
    rw [arcs_cons,List.map_append,List.sum_append,List.map_append,List.sum_append,
      ← a.contribution x,← ih,List.map_cons,List.sum_cons,Angle.coe_add]
    abel

theorem angle_nonneg (x : ℂ) (a : Panel S h) : 0 ≤ angleAt x a := by
  have hx : 0 < a.t.X := corner_pos a.t.posvw
  have hy : 0 < a.t.Y := corner_pos a.t.poswu
  have hz : 0 < a.t.Z := corner_pos a.t.pos
  unfold angleAt markAt
  split_ifs <;> linarith

theorem angle_positive {x q : ℂ} {ts : List (Panel S h)} (he : (x,q) ∈ arcs ts) :
    0 < (ts.map (angleAt x)).sum := by
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
  have hp : 0 < angleAt x a := by
    have hx : 0 < a.t.X := corner_pos a.t.posvw
    have hy : 0 < a.t.Y := corner_pos a.t.poswu
    have hz : 0 < a.t.Z := corner_pos a.t.pos
    simp only [Panel.arcs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
    unfold angleAt markAt
    rcases hm with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only [ite_true] <;> split_ifs <;> linarith
  have nn (l : List (Panel S h)) : 0 ≤ (l.map (angleAt x)).sum :=
    List.sum_nonneg (by
      intro y h
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      exact angle_nonneg _ _)
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ha
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  linarith [nn s,nn t]

/-- A nonempty interior star carries a positive integral number of full
turns. This only uses the paired incident directions at this vertex. -/
theorem full_turn {ts : List (Panel S h)} {w : List Arc} (b : Balanced ts w)
    {x : ℂ} (hi : x ∈ interior S w) (ho : Occupied ts w x) :
    2*π ≤ (ts.map (angleAt x)).sum := by
  obtain ⟨q,hq⟩ := interior_fan b hi ho
  have he := angle_class x ts
  rw [← interior_sum b hi (headAt x) (fun e hn => by simp [headAt,hn])] at he
  have hz : (((ts.map (angleAt x)).sum : ℝ) : Angle)=0 :=
    add_right_cancel (he.trans (zero_add _).symm)
  obtain ⟨n,hn⟩ := Angle.coe_eq_zero_iff.mp hz
  rw [zsmul_eq_mul] at hn
  have hp := angle_positive hq
  rw [← hn] at hp ⊢
  have hpos : 0 < (n:ℝ) := pos_of_mul_pos_left hp (by positivity)
  have hn' : (0:ℤ) < n := by exact_mod_cast hpos
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show (1:ℤ) ≤ n by omega))

end GroemerDisks.Plane.Net
end

