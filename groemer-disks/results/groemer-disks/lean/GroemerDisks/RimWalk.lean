module
public import GroemerDisks.SortedTour
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

theorem Route.sum {x y : ℂ} (h : Route x w y) :
    (w.map Prod.snd).sum-(w.map Prod.fst).sum=y-x := by
  induction w generalizing x with
  | nil =>
    change x=y at h
    simp [h]
  | cons e l ih =>
    rw [Route] at h
    rw [h.1,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    rw [show y-e.1=(y-e.2)+e.2-e.1 by abel,← ih h.2]
    abel

theorem ordered_tour (b : Balanced ts (rim S)) (hw : w.Perm (rim S)) (ho : InOrder w) :
    Tour w := by
  cases w with
  | nil => exact ⟨0,rfl⟩
  | cons e l =>
    obtain ⟨q,hq⟩ := ordered_path b hw ho [] (e:=e) (l:=l) rfl
    have hh := hq.sum
    rw [(hw.map _).sum_eq,(hw.map _).sum_eq,b.ends.sum_eq,sub_self] at hh
    have he := sub_eq_zero.mp hh.symm
    subst q
    exact ⟨_,hq⟩

theorem sorted_walk (g : Regular S h) (c : Complete ts) (hn : 2 ≤ S.card) :
    ∃ w : List Arc, w.Perm (rim S) ∧ Sorted (w.map vec) ∧ Tour w := by
  let le := fun a b : Arc => decide (key a ≤ key b)
  let l := (rim S).mergeSort le
  have hp : l.Perm (rim S) := List.mergeSort_perm _ _
  have hn' := hp.nodup_iff.mpr (rim_simple S)
  have aux := List.pairwise_mergeSort (le:=le)
    (by simp only [le,decide_eq_true_eq]; exact fun _ _ _ x y => x.trans y)
    (by intro a b; simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _)
    (rim S)
  have weak : l.Pairwise (fun a b => key a ≤ key b) := by
    simpa only [le,decide_eq_true_eq] using aux
  have strict : InOrder l := by
    apply (weak.and (List.nodup_iff_pairwise_ne.mp hn')).imp_of_mem
    intro a b ha hb h
    exact lt_of_le_of_ne h.1 (fun e => h.2 (key_inj (hp.mem_iff.mp ha) (hp.mem_iff.mp hb) e))
  refine ⟨l,hp,⟨?_,?_⟩,ordered_tour (c.balanced g) hp strict⟩
  · intro hh
    have ht := congrArg List.length hh
    rw [List.length_map,hp.length_eq,List.length_nil] at ht
    have := rim_length g hn
    omega
  rw [List.pairwise_map,List.pairwise_map]
  apply weak.imp
  intro a b h
  rcases Prod.Lex.le_iff.mp h with lt|⟨eq,_⟩
  · exact lt.le
  exact le_of_eq eq

/-- Carry a coherent cyclic order and the component bound through every
exposed obtuse deletion. -/
theorem reduce_walk (ts : List (Panel S h)) (w : List Arc) (a0 : Patch S ts w)
    (tour : Tour w) (hl : 2 ≤ w.length) :
    ∃ cut kept out, Reduced ts w cut kept out ∧ Patch S kept out ∧ Tour out := by
  have b := a0.bal
  by_cases hr : Ready ts
  · exact ⟨[],ts,w,⟨.refl _,.done _,b,hr,by simp,fun _ h => h,by simp,
      by simp [stretchSum]⟩,a0,tour⟩
  unfold Ready at hr
  push Not at hr
  obtain ⟨a,ha,hab,hx⟩ := hr
  have hu : (a.p,a.q) ∈ w := b.on_rim
    (List.mem_flatMap.mpr ⟨a,ha,by simp [Panel.arcs]⟩) hab
  obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp hu
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ha
  have pt : (s++a::t).Perm (a::(s++t)) := List.perm_middle
  have pw : (x++(a.p,a.q)::y).Perm ((a.p,a.q)::(y++x)) :=
    List.perm_middle.trans (.cons _ List.perm_append_comm)
  have hh := Patch.drop a (a0.move pt pw)
  have tt : Tour ((a.p,a.q)::(y++x)) := tour.cycle
  obtain ⟨cut,kept,out,u,patch,walk⟩ := reduce_walk (s++t) (splitAt a (y++x)) hh
    (tt.cut a.r) (by simp [splitAt])
  refine ⟨a::cut,kept,out,⟨pt.trans (.cons _ u.order),cut_step a x y hl hx.le u.changes,
    u.balance,u.finished,?_,fun _ h => u.sites _ (occupied_drop a pt pw b h),?_,?_⟩,patch,walk⟩
  · rw [u.count]
    simp [splitAt]; omega
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact hx.le
    exact u.angles _ h
  have per := ((pw.map vec).map fun z => ‖z‖).sum_eq
  change perimeter _ = perimeter _ at per
  rw [u.length,per,split_vec,List.map_cons,show vec (a.p,a.q)=a.t.u from a.ueq.symm,
    (a.t.remove _).2]
  simp only [stretchSum,List.map_cons,List.sum_cons]
  ring
termination_by ts.length
decreasing_by subst_vars; simp

end GroemerDisks.Plane.Net
end

