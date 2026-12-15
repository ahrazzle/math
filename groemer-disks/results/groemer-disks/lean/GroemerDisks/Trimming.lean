module
public import GroemerDisks.Pairing
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

def graph (ts : List (Panel S h)) (w : List Arc) := arcs ts ++ w.map Prod.swap

structure Balanced (ts : List (Panel S h)) (w : List Arc) : Prop where
  unique : (graph ts w).Nodup
  flip : ∀ e ∈ graph ts w, e.swap ∈ graph ts w
  real : ∀ e ∈ graph ts w, Link S h e.1 e.2

variable {ts us : List (Panel S h)} {w v : List Arc}

theorem Complete.balanced (g : Regular S h) (a : Complete ts) :
    Balanced ts (rim S) :=
  ⟨a.simple g,fun ⟨_,_⟩ he => (a.pool_iff g).mpr ((a.pool_iff g).mp he).symm,
    fun ⟨_,_⟩ he => (a.pool_iff g).mp he⟩

theorem Balanced.on_rim (b : Balanced ts w) (he : (p,q) ∈ arcs ts)
    (hn : (q,p) ∉ arcs ts) : (p,q) ∈ w := by
  have hh : (q,p) ∈ graph ts w := b.flip _ (List.mem_append_left _ he)
  exact (mem_flip _).mp ((List.mem_append.mp hh).resolve_left hn)

theorem Balanced.side (b : Balanced ts w) (he : (p,q) ∈ w) : Link S h p q :=
  (b.real (q,p) (List.mem_append_right _ ((mem_flip _).mpr he))).symm

theorem Balanced.move (b : Balanced ts w) (ht : ts.Perm us) (hw : w.Perm v) :
    Balanced us v := by
  have hp : (graph ts w).Perm (graph us v) :=
    (ht.flatMap_right Panel.arcs).append (hw.map Prod.swap)
  exact ⟨hp.nodup_iff.mp b.unique,fun e he => hp.mem_iff.mp (b.flip _ (hp.mem_iff.mpr he)),
    fun e he => b.real _ (hp.mem_iff.mpr he)⟩

def splitAt (a : Panel S h) (l : List Arc) := (a.p,a.r)::(a.r,a.q)::l

/-- Removing a face deletes exactly one undirected edge. -/
theorem remove_perm (a : Panel S h) (ts : List (Panel S h)) (l : List Arc) :
    (graph (a::ts) ((a.p,a.q)::l)).Perm
      ((a.p,a.q)::(a.q,a.p)::graph ts (splitAt a l)) := by
  let s := arcs ts
  let k := l.map Prod.swap
  let x := (a.q,a.r)
  let y := (a.r,a.p)
  have h1 : (s ++ y::x::k).Perm (y::x::(s++k)) :=
    List.perm_middle.trans (.cons _ List.perm_middle)
  have h2 : (x::y::(s++k)).Perm (s ++ y::x::k) :=
    (List.Perm.swap _ _ _).trans h1.symm
  have h3 : (x::y::(s ++ (a.q,a.p)::k)).Perm
      ((a.q,a.p)::x::y::(s++k)) :=
    List.perm_middle (l₁:=x::y::s)
  exact .cons _ (h3.trans (.cons _ h2))

theorem Balanced.drop (a : Panel S h) (b : Balanced (a::ts) ((a.p,a.q)::w)) :
    Balanced ts (splitAt a w) := by
  have hp := remove_perm a ts w
  have hn := hp.nodup_iff.mp b.unique
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have sub (e : Arc) (he : e ∈ graph ts (splitAt a w)) :
      e ∈ graph (a::ts) ((a.p,a.q)::w) := hp.mem_iff.mpr (by simp [he])
  refine ⟨hn.2.2,?_,fun e he => b.real e (sub e he)⟩
  rintro ⟨p,q⟩ he
  have hh := hp.mem_iff.mp (b.flip _ (sub _ he))
  simp only [List.mem_cons,Prod.swap_prod_mk,Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hh
  · exact False.elim (hn.2.1 he)
  · exact False.elim (hn.1.2 he)
  exact hh

theorem prefix_rotate (a b : List ℂ) {ts out}
    (h : Snip (b++a) ts out) : Snip (a++b) ts out := by
  induction a generalizing b with
  | nil => simpa using h
  | cons x a ih =>
    have hh := ih (b++[x]) (by simpa using h)
    rw [← List.append_assoc] at hh
    rw [List.cons_append]
    generalize (a++b) = l at hh ⊢
    cases l with
    | nil => exact hh
    | cons u l => exact Snip.rotate hh

theorem split_vec (a : Panel S h) (l : List Arc) :
    (splitAt a l).map vec = (-a.t.w)::(-a.t.v)::l.map vec := by
  simp [splitAt,vec,a.weq,a.veq]

theorem cut_step (a : Panel S h) (x y : List Arc) {ts out}
    (hl : 2 ≤ (x++(a.p,a.q)::y).length) (hx : π/2 ≤ a.t.X)
    (hs : Snip ((splitAt a (y++x)).map vec) ts out) :
    Snip ((x++(a.p,a.q)::y).map vec) (a.t::ts) out := by
  rw [List.map_append]
  apply prefix_rotate
  rw [split_vec,List.map_append] at hs
  rw [List.map_cons,List.cons_append,show vec (a.p,a.q)=a.t.u from a.ueq.symm]
  have hn : (y.map vec ++ x.map vec).length ≥ 1 := by
    simp at hl ⊢; omega
  generalize (y.map vec ++ x.map vec) = l at hs hn ⊢
  cases l with
  | nil => simp at hn
  | cons u l => exact Snip.pop _ hx hs

end GroemerDisks.Plane.Net
end

