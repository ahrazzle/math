module
public import GroemerDisks.Support
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

abbrev Arc := ℂ × ℂ
def vec (e : Arc) := e.2 - e.1
def cross (e : Arc) := det e.1 e.2

structure Flag (S : Finset ℂ) (h : Height) where
  p : ℂ
  q : ℂ
  r : ℂ
  cell : Cell S h p q r

def Flag.dir (a : Flag S h) : Arc := (a.p,a.q)

def Flag.facet (a : Flag S h) : Facet :=
  ⟨a.q-a.p,a.r-a.q,a.p-a.r,by abel,by
    convert a.cell.pos using 1
    simp only [orient,det,Complex.sub_re,Complex.sub_im]
    ring⟩

theorem Flag.across (g : Regular S h) (a b : Flag S h) (he : a.dir.swap = b.dir) :
    a.facet.neighbors b.facet := by
  obtain ⟨c,hq,hr,hb⟩ := a.cell.empty g
  have hp : a.q=b.p := congrArg Prod.fst he
  have hk : a.p=b.q := congrArg Prod.snd he
  unfold Facet.neighbors facet
  dsimp only
  rw [← hp,← hk,neg_sub,neg_sub]
  refine ⟨rfl,c-a.p,?_,?_,?_⟩ <;> rw [dist_sub_right,← dist_eq_norm]
  · exact hq
  · exact hr
  exact hb _ b.cell.third

structure Panel (S : Finset ℂ) (h : Height) extends Flag S h where
  t : Tri
  ueq : t.u = q-p
  veq : t.v = r-q
  weq : t.w = p-r

def Panel.flags (a : Panel S h) : List (Flag S h) :=
  [a.toFlag,⟨a.q,a.r,a.p,a.cell.cycle⟩,⟨a.r,a.p,a.q,a.cell.cycle.cycle⟩]

def Panel.arcs (a : Panel S h) : List Arc := [(a.p,a.q),(a.q,a.r),(a.r,a.p)]

theorem Panel.facets (a : Panel S h) : a.flags.map Flag.facet = a.t.facets := by
  cases a with
  | mk f t hu hv hw =>
    cases t
    dsimp only at hu hv hw
    subst_vars
    rfl

theorem Panel.distinct (a : Panel S h) : a.arcs.Nodup := by
  simp [arcs,a.cell.edge.ne,a.cell.cycle.edge.ne,a.cell.cycle.cycle.edge.ne.symm]

def arcs (ts : List (Panel S h)) := ts.flatMap Panel.arcs

@[simp] theorem arcs_cons (a : Panel S h) (ts : List (Panel S h)) :
    arcs (a::ts) = a.arcs ++ arcs ts := rfl

theorem arc_info {ts : List (Panel S h)} (he : (p,q) ∈ arcs ts) :
    ∃ r, Cell S h p q r ∧ (q,r) ∈ arcs ts ∧ (r,p) ∈ arcs ts := by
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp he
  have sub : ∀ e ∈ a.arcs, e ∈ arcs ts := fun e h => List.mem_flatMap.mpr ⟨a,ha,h⟩
  simp only [Panel.arcs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,a.cell,sub _ (by simp [Panel.arcs]),sub _ (by simp [Panel.arcs])⟩
  · exact ⟨_,a.cell.cycle,sub _ (by simp [Panel.arcs]),sub _ (by simp [Panel.arcs])⟩
  · exact ⟨_,a.cell.cycle.cycle,sub _ (by simp [Panel.arcs]),sub _ (by simp [Panel.arcs])⟩

theorem arc_next (g : Regular S h) {ts : List (Panel S h)} (f : Cell S h p q r)
    (he : (p,q) ∈ arcs ts) : (q,r) ∈ arcs ts ∧ (r,p) ∈ arcs ts := by
  obtain ⟨s,a,b,c⟩ := arc_info he
  rw [f.unique g a]
  exact ⟨b,c⟩

theorem Cell.panel (hs : separated S) (f : Cell S h p q r) :
    ∃ a : Panel S h, (p,q) ∈ a.arcs ∧ (q,r) ∈ a.arcs ∧ (r,p) ∈ a.arcs ∧
      ∀ e ∈ a.arcs, e=(p,q) ∨ e=(q,r) ∨ e=(r,p) := by
  obtain ⟨t,ht⟩ := from_points _ _ _ f.pos
    (hs _ f.second _ f.first f.edge.ne.symm)
    (hs _ f.third _ f.second f.cycle.edge.ne.symm)
    (hs _ f.first _ f.third f.cycle.cycle.edge.ne.symm)
  simp only [List.cons.injEq,and_true] at ht
  rcases ht with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · refine ⟨⟨⟨_,_,_,f⟩,t,u,v,w⟩,?_⟩
    simp [Panel.arcs]
  · refine ⟨⟨⟨_,_,_,f.cycle⟩,t,u,v,w⟩,?_⟩
    simp [Panel.arcs]
  · refine ⟨⟨⟨_,_,_,f.cycle.cycle⟩,t,u,v,w⟩,?_⟩
    simp [Panel.arcs]

structure Complete (ts : List (Panel S h)) : Prop where
  unique : (arcs ts).Nodup
  cover : ∀ {p q r}, Cell S h p q r → (p,q) ∈ arcs ts

/-- A finite list with one panel per lower triangle. Each side appears
at most once with a specified orientation, even in cocircular examples. -/
theorem panels_exist (g : Regular S h) (hs : separated S) :
    ∃ ts : List (Panel S h), Complete ts := by
  classical
  suffices aux : ∀ A : Finset Arc, ∃ ts : List (Panel S h), (arcs ts).Nodup ∧
      ∀ p q, (p,q) ∈ A → ∀ r, Cell S h p q r → (p,q) ∈ arcs ts by
    obtain ⟨ts,hn,hc⟩ := aux (S ×ˢ S)
    exact ⟨ts,hn,fun f => hc _ _ (mem_product.mpr ⟨f.first,f.second⟩) _ f⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨[],by simp [arcs]⟩
  | @insert e A _ ih =>
    obtain ⟨p,q⟩ := e
    obtain ⟨ts,hn,hc⟩ := ih
    by_cases step : ∃ r, Cell S h p q r ∧ (p,q) ∉ arcs ts
    · obtain ⟨r,f,hno⟩ := step
      obtain ⟨a,b,_,_,only⟩ := f.panel hs
      refine ⟨a::ts,?_,?_⟩
      · rw [arcs_cons,List.nodup_append]
        refine ⟨a.distinct,hn,?_⟩
        rintro e he _ hmem rfl
        rcases only e he with rfl|rfl|rfl
        · exact hno hmem
        · exact hno (arc_next g f.cycle hmem).2
        exact hno (arc_next g f.cycle.cycle hmem).1
      intro x y he z hx
      rw [arcs_cons,List.mem_append]
      rcases mem_insert.mp he with he|he
      · left; rw [he]; exact b
      exact .inr (hc _ _ he z hx)
    refine ⟨ts,hn,?_⟩
    intro x y he z hx
    rcases mem_insert.mp he with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact by_contra fun h => step ⟨z,hx,h⟩
    exact hc _ _ he z hx

end GroemerDisks.Plane.Net
end

