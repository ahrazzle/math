module
public import GroemerDisks.SmallSets
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {A : Finset ℂ} {ts : List (Panel S h)} {w : List Arc}

theorem Regular.restrict (g : Regular S h) (ha : A ⊆ S) : Regular A h where
  strict := fun p hp x hx => g.strict p (ha hp) x (ha hx)
  generic := fun p hp q hq r hr x hx => g.generic p (ha hp) q (ha hq) r (ha hr) x (ha hx)
  preserve := fun p hp q hq r hr x hx => g.preserve p (ha hp) q (ha hq) r (ha hr) x (ha hx)

theorem Link.restrict (e : Link S h p q) (ha : A ⊆ S) (hp : p ∈ A) (hq : q ∈ A) :
    Link A h p q := by
  obtain ⟨z,hz,he⟩ := e.witness
  exact ⟨hp,hq,e.ne,z,fun x hx => hz x (ha hx),he⟩

theorem line_zero {x y z : ℂ} (ne : p ≠ q) (hx : orient p q x=0)
    (hy : orient p q y=0) (hz : orient p q z=0) : orient x y z=0 := by
  apply (mul_eq_zero.mp (show dot (q-p) (q-p)*orient x y z=0 from ?_)).resolve_left
    (len_pos ne).ne'
  simp only [dot,orient,det,Complex.sub_re,Complex.sub_im] at *
  linear_combination ((q.re-p.re)*(z.re-y.re)+(q.im-p.im)*(z.im-y.im))*hx +
    ((q.re-p.re)*(x.re-z.re)+(q.im-p.im)*(x.im-z.im))*hy +
    ((q.re-p.re)*(y.re-x.re)+(q.im-p.im)*(y.im-x.im))*hz

theorem rim_three (g : Regular S h) (c : Complete ts) (hn : 3 ≤ S.card) :
    3 ≤ (rim S).length := by
  by_contra! ht
  have hl := rim_length g (by omega)
  have cnt := c.euler g (Finset.card_pos.mp (by omega))
  have ht' : 0 < ts.length := by omega
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp ht'
  have aux : ∃ p q r s, rim S=[(p,q),(r,s)] := by
    generalize rim S = l at ht hl ⊢
    cases l with
    | nil => simp at hl
    | cons e l =>
      obtain ⟨p,q⟩ := e
      cases l with
      | nil => simp at hl
      | cons f l =>
        obtain ⟨r,s⟩ := f
        cases l with
        | nil => exact ⟨_,_,_,_,rfl⟩
        | cons => simp at ht; omega
  obtain ⟨p,q,r,s,eq⟩ := aux
  have b := (c.balanced g).ends
  have e : HullSide S p q := mem_rim.mp (by simp [eq])
  have f : HullSide S r s := mem_rim.mp (by simp [eq])
  rw [eq] at b
  have h1 := b.mem_iff.mp (show p ∈ [(p,q),(r,s)].map Prod.fst by simp)
  have h2 := b.mem_iff.mpr (show q ∈ [(p,q),(r,s)].map Prod.snd by simp)
  simp [e.ne] at h1
  simp [e.ne.symm] at h2
  subst r s
  have line : ∀ x ∈ S, orient p q x=0 := by
    intro x hx
    have hh := f.side _ hx
    rw [reverse] at hh
    exact le_antisymm (neg_nonneg.mp hh) (e.side _ hx)
  exact a.cell.pos.ne' (line_zero e.ne (line _ a.cell.first)
    (line _ a.cell.second) (line _ a.cell.third))

/-- An induced subgraph sits in the regular triangulation of its own
site set. Its directed edge count is bounded using its own hull. -/
theorem planar_hits (g : Regular S h) (hs : separated S) (b : Balanced ts w)
    (ha : A ⊆ S) (hn : 3 ≤ A.card) : hits A A (arcs ts) + 12 ≤ 6*A.card := by
  have ga := g.restrict ha
  obtain ⟨us,c⟩ := panels_exist ga (fun p hp q hq => hs p (ha hp) q (ha hq))
  let l := (arcs ts).filter (fun e => decide (e.1 ∈ A ∧ e.2 ∈ A))
  have hl : l.Nodup := (List.nodup_append.mp b.unique).1.filter _
  have sub : l ⊆ pool us := by
    rintro ⟨p,q⟩ he
    simp only [l,List.mem_filter,decide_eq_true_eq] at he
    have e := b.real _ (List.mem_append_left _ he.1)
    exact (c.pool_iff ga).mpr (e.restrict ha he.2.1 he.2.2)
  have ht := hl.length_le_of_subset sub
  rw [pool_length] at ht
  have := rim_three ga c hn
  have := c.euler ga (Finset.card_pos.mp (by omega))
  change l.length + 12 ≤ _
  omega

theorem Panel.once (a : Panel S h) (A : Finset ℂ) :
    hits A S a.arcs ≤ 1+hits A A a.arcs := by
  by_cases hp : a.p ∈ A <;> by_cases hq : a.q ∈ A <;> by_cases hr : a.r ∈ A <;>
    simp [hits,arcs,hp,hq,hr,a.cell.first,a.cell.second,a.cell.third]

theorem hit_once (ts : List (Panel S h)) (A : Finset ℂ) :
    hits A S (arcs ts) ≤ ts.length + hits A A (arcs ts) := by
  induction ts with
  | nil => simp [hits,arcs]
  | cons a l ih =>
    rw [arcs_cons,hits_append,hits_append,List.length_cons]
    have := a.once A
    omega

end GroemerDisks.Plane.Net
end

