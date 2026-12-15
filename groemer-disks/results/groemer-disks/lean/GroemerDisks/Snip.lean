module
public import GroemerDisks.Assembly

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Remove a triangle along an exposed edge. Each step acts on actual
vectors. No bound on the total negative turn is supplied. -/

inductive Snip : List ℂ → List Tri → List ℂ → Prop
  | done (w : List ℂ) : Snip w [] w
  | rotate {u v l ts w} : Snip (v::(l++[u])) ts w → Snip (u::v::l) ts w
  | pop {v l ts w} (t : Tri) (hx : π/2 ≤ t.X) :
      Snip ((-t.w)::(-t.v)::v::l) ts w → Snip (t.u::v::l) (t::ts) w

theorem Tri.reverse_base (t : Tri) {a : Ray} (h : matchesRay t.u a) :
    matchesRay (-t.w) ⟨a.h+scale*t.Y,‖-t.w‖⟩ ∧
    matchesRay (-t.v) ⟨a.h-scale*t.Z,‖-t.v‖⟩ := by
  have hu : t.u ≠ 0 := norm_pos_iff.mp (by linarith [t.su])
  have hv : t.v ≠ 0 := norm_pos_iff.mp (by linarith [t.sv])
  have hw : t.w ≠ 0 := norm_pos_iff.mp (by linarith [t.sw])
  have h1 := ray_of_angle (a:=t.u.arg+t.Y) (z:=-t.w) (by
    rw [Y,corner,Angle.coe_add,Angle.coe_sub,turn_class hw hu,Complex.arg_neg_coe_angle hw]
    abel)
  have h2 := ray_of_angle (a:=t.u.arg-t.Z) (z:=-t.v) (by
    rw [Z,corner,Angle.coe_sub,Angle.coe_sub,turn_class hu hv,Complex.arg_neg_coe_angle hv]
    rw [sub_sub_eq_add_sub,Angle.sub_coe_pi_eq_add_coe_pi]
    abel)
  obtain ⟨k,rfl⟩ := h
  constructor
  · convert h1.full k using 1; simp only [edge,Ray.lift,Ray.mk.injEq,and_true]; ring
  convert h2.full k using 1; simp only [edge,Ray.lift,Ray.mk.injEq,and_true]; ring

theorem Tri.stretch (t : Tri) : t.face.stretch=‖t.v‖+‖t.w‖-‖t.u‖ := by
  rw [← t.lengths.1,← t.lengths.2.1,← t.lengths.2.2,Face.stretch]
  split <;> ring

theorem Tri.remove (t : Tri) (l : List ℂ) :
    twice (t.u::l) = twice ((-t.w)::(-t.v)::l) + 2*t.face.area ∧
    perimeter ((-t.w)::(-t.v)::l) = perimeter (t.u::l) + t.face.stretch := by
  constructor
  · have hw : t.w= -(t.u+t.v) := by rw [← neg_eq_iff_add_eq_zero.mpr t.close]
    rw [t.area,hw]
    simp only [twice,List.sum_cons,det,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im]
    ring
  rw [t.stretch]
  simp only [perimeter,List.map_cons,List.sum_cons,norm_neg]
  ring

theorem Snip.account {u ts w} (h : Snip u ts w) (hw : w.sum=0) :
    u.sum=w.sum ∧ twice u=twice w+2*areas ts ∧
    perimeter u=perimeter w-stretchSum (ts.map Tri.face) := by
  induction h with
  | done w => simp [areas,areaSum,stretchSum]
  | @rotate a b l ts w _ ih =>
    specialize ih hw
    have hc : ([a]++(b::l)).sum=0 := by
      rw [List.sum_append,add_comm,← List.sum_append]
      exact ih.1.trans hw
    refine ⟨hc.trans hw.symm, (twice_cycle [a] (b::l) hc).trans ih.2.1,?_⟩
    rw [← ih.2.2]
    simp [perimeter]
    ring
  | @pop v l ts w t hx _ ih =>
    specialize ih hw
    obtain ⟨h1,h2⟩ := t.remove (v::l)
    refine ⟨?_,?_,?_⟩
    · rw [← ih.1]
      simp only [List.sum_cons]
      have hu : t.u= -t.w + -t.v := by
        rw [← neg_eq_iff_add_eq_zero.mpr t.close]; abel
      rw [hu]; abel
    · rw [h1,ih.2.1]
      simp only [areas,areaSum,List.map_cons,List.sum_cons]
      ring
    rw [ih.2.2] at h2
    simp only [stretchSum,List.map_cons,List.sum_cons] at h2 ⊢
    linarith

def lastHeading (x : ℝ) : List ℝ → ℝ
  | [] => x
  | y::l => lastHeading y l

theorem turns_concat (x : ℝ) (l l' : List ℝ) :
    turnsFrom x (l++l') = turnsFrom x l ++ turnsFrom (lastHeading x l) l' := by
  induction l generalizing x with
  | nil => simp [turnsFrom,lastHeading]
  | cons a l ih => simp only [List.cons_append,turnsFrom,lastHeading,ih]

theorem rotate_exterior (r s : Ray) (l : List Ray) :
    (exterior r (s::l)).Perm (exterior s (l++[r.lift 1])) := by
  have hh : (r.lift 1).h=r.h+6 := by simp [Ray.lift]
  have hd : s.h+6-(r.h+6)=s.h-r.h := by ring
  simp only [exterior,chain,List.map_cons,List.map_append,List.map_nil,List.cons_append,
    List.nil_append,turnsFrom,hh,List.append_assoc]
  rw [turns_concat,turns_concat s.h (l.map Ray.h)]
  simp only [turnsFrom,hd]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    List.perm_append_comm (l₁:=[s.h-r.h])
      (l₂:=turnsFrom s.h (l.map Ray.h)++[r.h+6-lastHeading s.h (l.map Ray.h)])

theorem face_cut {l : List ℝ} {ds : List Face} {x y : ℝ} (t : Tri)
    (hx : π/2 ≤ t.X) (h : Cuts ds (x::y::l)) :
    Cuts (t.face::ds) ((x+scale*t.Y)::(y+scale*t.Z)::(scale*(t.X-π))::l) := by
  rcases le_total t.Y t.Z with hl|hl
  · have hh := Cuts.step t.face hx (Cuts.perm h (List.Perm.swap y x l))
    have h1 : t.face.y=t.Z := max_eq_right hl
    have h2 : t.face.z=t.Y := min_eq_left hl
    rw [h1,h2] at hh
    exact .perm hh (List.Perm.swap _ _ _)
  have hh := Cuts.step t.face hx h
  have h1 : t.face.y=t.Y := max_eq_left hl
  have h2 : t.face.z=t.Z := min_eq_right hl
  rw [h1,h2] at hh
  exact hh

def firstLeg (t : Tri) (a : Ray) : Ray := ⟨a.h+scale*t.Y,‖-t.w‖⟩
def secondLeg (t : Tri) (a : Ray) : Ray := ⟨a.h-scale*t.Z,‖-t.v‖⟩

theorem snip_exterior (a b : Ray) (l : List Ray) {ds} (t : Tri) (hx : π/2 ≤ t.X)
    (h : Cuts ds (exterior a (b::l))) :
    Cuts (t.face::ds) (exterior (firstLeg t a) (secondLeg t a::b::l)) := by
  let m := turnsFrom b.h (l.map Ray.h)
  let z := lastHeading b.h (l.map Ray.h)
  let x := a.h+6-z
  let y := b.h-a.h
  have ho : exterior a (b::l) = y::(m++[x]) := by
    simp only [exterior,chain,List.map_cons,List.cons_append,turnsFrom,turns_concat]
    rfl
  have hn : exterior (firstLeg t a) (secondLeg t a::b::l) =
      (scale*(t.X-π))::(y+scale*t.Z)::(m++[x+scale*t.Y]) := by
    have hv : a.h-scale*t.Z-(a.h+scale*t.Y)=scale*(t.X-π) := by
      linarith [congrArg (scale * ·) t.sum]
    have hw : b.h-(a.h-scale*t.Z)=y+scale*t.Z := by unfold y; ring
    have hu : a.h+scale*t.Y+6-z=x+scale*t.Y := by unfold x; ring
    simp only [exterior,chain,List.map_cons,List.cons_append,turnsFrom,firstLeg,secondLeg,
      turns_concat,hv,hw]
    change _::_::(m++[a.h+scale*t.Y+6-z])=_
    rw [hu]
  rw [ho] at h
  rw [hn]
  have he : Cuts ds (x::y::m) := .perm h (List.perm_append_comm (l₁:=y::m) (l₂:=[x]))
  apply Cuts.perm (face_cut t hx he)
  have hh := List.perm_append_comm (l₁:=[x+scale*t.Y]) (l₂:=(y+scale*t.Z)::(scale*(t.X-π))::m)
  exact hh.trans (List.Perm.swap _ _ _)

def Lifted (w : List ℂ) (ds : List Face) : Prop :=
  ∃ a l, List.Forall₂ matchesRay w (a::l) ∧ Cuts ds (exterior a l)

private theorem append_match {l s z a} (h : List.Forall₂ matchesRay l s)
    (ha : matchesRay z a) : List.Forall₂ matchesRay (l++[z]) (s++[a]) := by
  induction h with
  | nil => exact .cons ha .nil
  | cons hr _ ih => exact .cons hr ih

theorem Snip.lifted {u ts w} (h : Snip u ts w) {ds} (hu : Lifted u ds) :
    Lifted w (ts.reverse.map Tri.face ++ ds) := by
  induction h generalizing ds with
  | done => simpa using hu
  | @rotate a b l ts w _ ih =>
    apply ih
    obtain ⟨r,rs,ha,hc⟩ := hu
    cases ha with
    | cons hr hrest =>
      cases hrest with
      | @cons _ s _ ss hs ht =>
        exact ⟨s,ss++[r.lift 1],.cons hs (append_match ht (hr.full 1)),
          .perm hc (rotate_exterior r s ss)⟩
  | @pop b l ts w t hx _ ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append]
    apply ih
    obtain ⟨r,rs,ha,hc⟩ := hu
    cases ha with
    | cons hr hrest =>
      cases hrest with
      | @cons _ s _ ss hs ht =>
        exact ⟨firstLeg t r,secondLeg t r::s::ss,
          .cons (t.reverse_base hr).1 (.cons (t.reverse_base hr).2 (.cons hs ht)),
          snip_exterior r s ss t hx hc⟩

/-- An initially convex chain using the principal arguments, cut after
the branch line. Cyclic rotation afterward is allowed by Snip. -/
def Sorted (w : List ℂ) := w ≠ [] ∧ (w.map Complex.arg).Pairwise (· ≤ ·)

theorem positive_differences (x : ℝ) (l : List ℝ) (h : (x::l).Pairwise (· ≤ ·)) :
    ∀ y ∈ turnsFrom x l, 0 ≤ y := by
  induction l generalizing x with
  | nil => simp [turnsFrom]
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [turnsFrom]
    intro y hy
    rcases List.mem_cons.mp hy with rfl|he
    · exact sub_nonneg.mpr (h.1 a (by simp))
    exact ih _ h.2 y he

theorem Sorted.lifted {w} (h : Sorted w) : Lifted w [] := by
  obtain ⟨hne,hs⟩ := h
  cases w with
  | nil => contradiction
  | cons z w =>
    refine ⟨edge z,w.map edge,edge_all (z::w),.start _ ?_⟩
    apply positive_differences
    have hm : (edge z).h::(w.map edge).map Ray.h =
        ((z::w).map Complex.arg).map (fun a => scale*a) := by
      simp [edge,Function.comp_def]
    unfold chain
    rw [← List.cons_append,hm,List.pairwise_append]
    refine ⟨?_,by simp,?_⟩
    · rw [List.pairwise_map]
      exact hs.imp (fun h' => mul_le_mul_of_nonneg_left h' scale_pos.le)
    intro a ha b hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_singleton] at hb
    rw [hb]
    change scale*q.arg ≤ scale*z.arg + 6
    linarith [scale_pi,mul_lt_mul_of_pos_left (Complex.arg_lt_arg_add_two_pi q z) scale_pos]

end GroemerDisks.Plane
end

