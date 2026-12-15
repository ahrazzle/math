module
public import GroemerDisks.Trimming
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

theorem incoming (g : Regular S h) (hn : 2 ≤ S.card) {d : ℂ} (hd : Generic S d) :
    ∃ p q, (q,p) ∈ rim S ∧ dot d p < dot d q ∧ ∀ x ∈ S, dot d p ≤ dot d x := by
  classical
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hn
  obtain ⟨p,hp,hm⟩ := S.exists_min_image (dot d) ⟨x,hx⟩
  have up : ∃ r ∈ S, dot d p < dot d r := by
    by_cases e : p=x
    · exact ⟨y,hy,lt_of_le_of_ne (hm y hy) (hd _ hp _ hy (e.symm ▸ hne))⟩
    exact ⟨x,hx,lt_of_le_of_ne (hm x hx) (hd _ hp _ hx e)⟩
  obtain ⟨q,b⟩ := last_exists g hp up
  refine ⟨p,q,(rim_iff g).mpr ⟨b.link.symm,?_⟩,b.up,hm⟩
  rintro ⟨r,f⟩
  exact b.unused ⟨b.up,r,f,lt_of_le_of_ne (hm r f.third)
    (hd _ hp _ f.third f.cycle.cycle.edge.ne.symm)⟩

theorem rim_length (g : Regular S h) (hn : 2 ≤ S.card) : 2 ≤ (rim S).length := by
  obtain ⟨d,hd⟩ := direction S
  obtain ⟨p,q,hp,hu,_⟩ := incoming g hn hd
  have neg (x : ℂ) : dot (-d) x = -dot d x := by simp [dot]; ring
  have nd : Generic S (-d) := by
    intro p hp q hq hne
    rw [neg,neg,Ne,neg_inj]
    exact hd p hp q hq hne
  obtain ⟨x,y,hx,hv,_⟩ := incoming g hn nd
  rw [neg,neg] at hv
  have hne : (q,p) ≠ (y,x) := by
    intro e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    linarith
  have he : [(q,p),(y,x)].Nodup := by simp only [List.nodup_cons,List.mem_singleton,
    hne,List.not_mem_nil,List.nodup_nil,not_false_eq_true,and_self]
  exact he.length_le_of_subset (by simp [List.subset_def,hp,hx])

def Occupied (ts : List (Panel S h)) (w : List Arc) (p : ℂ) :=
  ∃ q, (p,q) ∈ graph ts w

theorem occupied_drop (a : Panel S h) {ts us : List (Panel S h)} {w v : List Arc}
    (pt : ts.Perm (a::us)) (pw : w.Perm ((a.p,a.q)::v)) (b : Balanced ts w)
    (hp : Occupied ts w p) : Occupied us (splitAt a v) p := by
  obtain ⟨q,hq⟩ := hp
  have he : (graph ts w).Perm (graph (a::us) ((a.p,a.q)::v)) :=
    (pt.flatMap_right Panel.arcs).append (pw.map Prod.swap)
  have hh := (he.trans (remove_perm a us v)).mem_iff.mp hq
  simp only [List.mem_cons,Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
  · exact ⟨a.r,(Balanced.drop a (b.move pt pw)).flip (a.r,a.p)
      (List.mem_append_right _ (by simp [splitAt]))⟩
  · exact ⟨a.r,List.mem_append_right _ (by simp [splitAt])⟩
  exact ⟨q,h⟩

structure Reduced (ts : List (Panel S h)) (w : List Arc)
    (cut kept : List (Panel S h)) (out : List Arc) : Prop where
  order : ts.Perm (cut++kept)
  changes : Snip (w.map vec) (cut.map Panel.t) (out.map vec)
  balance : Balanced kept out
  finished : Ready kept
  count : out.length=w.length+cut.length
  sites : ∀ p, Occupied ts w p → Occupied kept out p
  angles : ∀ a ∈ cut, π/2 ≤ a.t.X
  length : perimeter (out.map vec) = perimeter (w.map vec) +
    stretchSum (cut.map fun a => a.t.face)

variable {ts : List (Panel S h)} {w : List Arc}

theorem reduce (ts : List (Panel S h)) (w : List Arc) (b : Balanced ts w)
    (hl : 2 ≤ w.length) : ∃ cut kept out, Reduced ts w cut kept out := by
  by_cases hr : Ready ts
  · exact ⟨[],ts,w,.refl _,.done _,b,hr,by simp,fun _ h => h,by simp,by simp [stretchSum]⟩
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
  have hh := Balanced.drop a (b.move pt pw)
  obtain ⟨cut,kept,out,u⟩ := reduce (s++t) (splitAt a (y++x)) hh (by simp [splitAt])
  refine ⟨a::cut,kept,out,pt.trans (.cons _ u.order),cut_step a x y hl hx.le u.changes,
    u.balance,u.finished,?_,fun _ h => u.sites _ (occupied_drop a pt pw b h),?_,?_⟩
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

