module
public import GroemerDisks.Restriction
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

open scoped Classical
variable {A : Finset ℂ} {ts : List (Panel S h)} {w : List Arc}

def exteriorArc (A : Finset ℂ) (e : Arc) : Bool := decide (e.1 ∉ A ∧ e.2 ∉ A)

theorem Balanced.complement (b : Balanced ts w) (ha : A ⊆ interior S w) :
    let l := (arcs ts).filter fun e => !exteriorArc A e
    l.Perm (l.map Prod.swap) := by
  let l := (arcs ts).filter fun e => !exteriorArc A e
  have hn : l.Nodup := (List.nodup_append.mp b.unique).1.filter _
  have no (e : Arc) (he : e ∈ w) : exteriorArc A e.swap=true := by
    simp only [exteriorArc,Prod.fst_swap,Prod.snd_swap,decide_eq_true_eq]
    exact ⟨fun h => (inside_iff.mp (ha h)).2 (b.ends.mem_iff.mpr (List.mem_map_of_mem he)),
      fun h => (inside_iff.mp (ha h)).2 (List.mem_map_of_mem he)⟩
  have flip (e : Arc) (he : e ∈ l) : e.swap ∈ l := by
    obtain ⟨h1,h2⟩ := List.mem_filter.mp he
    have hf := b.flip e (List.mem_append_left _ h1)
    have h3 : (!exteriorArc A e.swap)=true := by
      simpa only [exteriorArc,Prod.fst_swap,Prod.snd_swap,and_comm] using h2
    refine List.mem_filter.mpr ⟨(List.mem_append.mp hf).resolve_right ?_,h3⟩
    intro hh
    obtain ⟨x,hx,hxx⟩ := List.mem_map.mp hh
    rw [← hxx,no _ hx] at h3
    contradiction
  apply (List.perm_ext_iff_of_nodup hn (hn.map Prod.swap_injective)).mpr
  rintro ⟨p,q⟩
  rw [mem_flip]
  exact ⟨flip _,flip _⟩

theorem nonzero_polygon (l : List Arc)
    (hm : ∀ f : ℂ → ℕ, (l.map fun e => f e.1).sum = (l.map fun e => f e.2).sum)
    (hp : 0 < (l.map cross).sum) : 3 ≤ l.length := by
  cases l with
  | nil => simp at hp
  | cons e l =>
    obtain ⟨p,q⟩ := e
    cases l with
    | nil =>
      have hh := hm (fun z => if z=p then 1 else 0)
      by_cases eq : q=p
      · subst q; simp [cross,det,mul_comm] at hp
      simp [eq] at hh
    | cons f l =>
      obtain ⟨r,s⟩ := f
      cases l with
      | cons => simp
      | nil =>
        have h1 := hm (fun z => if z=p then 1 else 0)
        have h2 := hm (fun z => if z=r then 1 else 0)
        simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero] at h1 h2 hp
        have he : p=q ∧ r=s ∨ p=s ∧ r=q := by split_ifs at h1 h2 <;> grind
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [cross,det] at hp <;> linarith

theorem surface_pos (ht : 0 < ts.length) : 0 < surface ts := by
  induction ts with
  | nil => contradiction
  | cons a l ih =>
    have h0 : 0 ≤ surface l := by
      rcases Nat.eq_zero_or_pos l.length with he|he
      · rw [List.length_eq_zero_iff.mp he]; simp [surface]
      exact (ih he).le
    change 0 < a.t.face.area + surface l
    rw [a.t.area]
    linarith [a.t.pos]

/-- There are at least three directed triangle edges with both ends outside
any set of interior vertices. Pair the complementary arcs. The selected
ones carry all the signed area, so cannot form an empty walk or a digon. -/
theorem outside_three (b : Balanced ts w) (ha : A ⊆ interior S w) (ht : 0 < ts.length) :
    3 ≤ ((arcs ts).filter (exteriorArc A)).length := by
  let l := (arcs ts).filter fun e => !exteriorArc A e
  have hf : l.Perm (l.map Prod.swap) := b.complement ha
  have perm := List.filter_append_perm (exteriorArc A) (arcs ts)
  apply nonzero_polygon
  · intro f
    have hh := arc_ends ts f
    rw [← (perm.map _).sum_eq,← (perm.map (fun e => f e.2)).sum_eq] at hh
    simp only [List.map_append,List.sum_append] at hh
    have hc := (hf.map (fun e => f e.1)).sum_eq
    simp only [List.map_map,Function.comp_def,Prod.fst_swap,l] at hc
    rw [hc] at hh
    exact Nat.add_right_cancel hh
  have hh := (perm.map cross).sum_eq
  rw [List.map_append,List.sum_append,internal_area] at hh
  have hc := (hf.map cross).sum_eq
  rw [flip_cross] at hc
  unfold l at hc
  linarith [surface_pos ht]

theorem Panel.exact (a : Panel S h) (A : Finset ℂ) :
    2*hits A S a.arcs + (a.arcs.filter (exteriorArc A)).length =
      3+hits A A a.arcs := by
  by_cases hp : a.p ∈ A <;> by_cases hq : a.q ∈ A <;> by_cases hr : a.r ∈ A <;>
    simp [hits,arcs,exteriorArc,hp,hq,hr,a.cell.first,a.cell.second,a.cell.third]

theorem exact_hits (ts : List (Panel S h)) (A : Finset ℂ) :
    2*hits A S (arcs ts) + ((arcs ts).filter (exteriorArc A)).length =
      3*ts.length + hits A A (arcs ts) := by
  induction ts with
  | nil => simp [hits,arcs]
  | cons a l ih =>
    rw [arcs_cons,hits_append,hits_append,List.length_cons,List.filter_append,List.length_append]
    have := a.exact A
    omega

end GroemerDisks.Plane.Net
end

