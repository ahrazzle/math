module
public import GroemerDisks.FanGap
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

structure Opening (a : Panel S h) (p q r : ℂ) : Prop where
  cell : Cell S h p q r
  order : a.arcs.Perm [(p,q),(q,r),(r,p)]
  word : Assembly [a.t] [q-p,r-q,p-r]

variable {a : Panel S h}

theorem Opening.cycle (o : Opening a p q r) : Opening a q r p :=
  ⟨o.cell.cycle,o.order.trans (List.perm_append_comm (l₁:=[(p,q)]) (l₂:=[(q,r),(r,p)])),
    Assembly.cycle (a:=[q-p]) (b:=[r-q,p-r]) o.word⟩

theorem Panel.opening (a : Panel S h) : Opening a a.p a.q a.r := by
  refine ⟨a.cell,.refl _,?_⟩
  have hc := Assembly.cell a.t
  rw [Tri.boundary,a.ueq,a.veq,a.weq] at hc
  exact hc

theorem open_at (he : (p,q) ∈ arcs ts) : ∃ a ∈ ts, ∃ r, Opening a p q r := by
  obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp he
  refine ⟨a,ha,?_⟩
  simp only [Panel.arcs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,a.opening⟩
  · exact ⟨_,a.opening.cycle⟩
  exact ⟨_,a.opening.cycle.cycle⟩

def detour (p q r : ℂ) (w : List Arc) := (p,r)::(r,q)::w

theorem Opening.graphPerm (o : Opening a p q r) (ts : List (Panel S h)) (l : List Arc) :
    (Net.graph (a::ts) ((p,q)::l)).Perm
      ((p,q)::(q,p)::Net.graph ts (detour p q r l)) := by
  let s := arcs ts
  let k := l.map Prod.swap
  let x := (q,r)
  let y := (r,p)
  have h1 : (s ++ y::x::k).Perm (y::x::(s++k)) :=
    List.perm_middle.trans (.cons _ List.perm_middle)
  have h2 : (x::y::(s++k)).Perm (s ++ y::x::k) :=
    (List.Perm.swap _ _ _).trans h1.symm
  have h3 : (x::y::(s ++ (q,p)::k)).Perm
      ((q,p)::x::y::(s++k)) :=
    List.perm_middle (l₁:=x::y::s)
  exact ((o.order.append_right (arcs ts)).append_right (((p,q)::l).map Prod.swap)).trans
    (.cons _ (h3.trans (.cons _ h2)))

theorem Opening.pop (o : Opening a p q r) (b : Patch U (a::ts) ((p,q)::w)) :
    Patch U ts (detour p q r w) := by
  have hp := o.graphPerm ts w
  have hn := hp.nodup_iff.mp b.bal.unique
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have sub (e : Arc) (he : e ∈ graph ts (detour p q r w)) :
      e ∈ graph (a::ts) ((p,q)::w) := hp.mem_iff.mpr (by simp [he])
  refine ⟨⟨hn.2.2,?_,fun e he => b.bal.real e (sub e he)⟩,b.sub,
    fun e he => b.sites e (sub e he),?_⟩
  · rintro ⟨x,y⟩ he
    have hh := hp.mem_iff.mp (b.bal.flip _ (sub _ he))
    simp only [List.mem_cons,Prod.swap_prod_mk,Prod.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hh
    · exact False.elim (hn.2.1 he)
    · exact False.elim (hn.1.2 he)
    exact hh
  intro f hf
  have hx : f r=f p := hf (r,p) (List.mem_append_right _ (by simp [detour]))
  have hy : f q=f r := hf (q,r) (List.mem_append_right _ (by simp [detour]))
  have hc := b.chi f (by
    intro e he
    have hh := hp.mem_iff.mp he
    simp only [List.mem_cons] at hh
    rcases hh with rfl|rfl|hh
    · exact (hy.trans hx).symm
    · exact hy.trans hx
    exact hf _ hh)
  simp only [detour,List.length_cons] at hc ⊢
  omega

theorem inner_count {a : Panel S h} (o : Opening a p q r) (hq : q ∉ I)
    (ts : List (Panel S h)) (w : List Arc) :
    (innerWord I (graph (a::ts) ((p,q)::w))).length =
    (innerWord I (graph ts (detour p q r w))).length := by
  have hh := ((o.graphPerm ts w).filter (fun e => decide (Within I e))).length_eq
  simpa [innerWord,Within,hq] using hh

end GroemerDisks.Plane.Net
end

