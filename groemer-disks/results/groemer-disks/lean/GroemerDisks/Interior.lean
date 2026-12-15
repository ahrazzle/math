module
public import GroemerDisks.BoundaryBound
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {ts kept cut : List (Panel S h)} {w out : List Arc} {x : ℂ}

theorem Complete.occupied (g : Regular S h) (c : Complete ts) (hn : 2 ≤ S.card)
    (hp : p ∈ S) : Occupied ts (rim S) p := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hn
  have ex : ∃ z ∈ S, p ≠ z := by
    by_cases e : p=x
    · exact ⟨y,hy,e.symm ▸ hne⟩
    exact ⟨x,hx,e⟩
  obtain ⟨z,hz,hpz⟩ := ex
  obtain ⟨q,e,_⟩ := g.ascend hp (z-p) ⟨z,hz,len_pos hpz⟩
  exact ⟨q,(c.pool_iff g).mpr e⟩

theorem Balanced.sum (b : Balanced ts w) {A : Type} [AddCommMonoid A] (f : Arc → A) :
    ((graph ts w).map f).sum = ((graph ts w).map (fun e => f e.swap)).sum := by
  have hp : (graph ts w).Perm ((graph ts w).map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup b.unique (b.unique.map Prod.swap_injective)).mpr
    rintro ⟨p,q⟩
    rw [mem_flip]
    exact ⟨b.flip _,b.flip _⟩
  simpa only [List.map_map,Function.comp_def] using (hp.map f).sum_eq

theorem arc_ends (ts : List (Panel S h)) {A : Type} [AddCommMonoid A] (f : ℂ → A) :
    ((arcs ts).map fun e => f e.1).sum = ((arcs ts).map fun e => f e.2).sum := by
  induction ts with
  | nil => rfl
  | cons a l ih =>
    simp only [arcs_cons,Panel.arcs,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,ih]
    ac_rfl

theorem Balanced.ends (b : Balanced ts w) :
    (w.map Prod.fst).Perm (w.map Prod.snd) := by
  classical
  have hh (z : ℂ) : (w.map Prod.fst).count z = (w.map Prod.snd).count z := by
    let f := fun x : ℂ => if z=x then 1 else (0:ℕ)
    have count (l : List Arc) (k : Arc → ℂ) :
        (l.map k).count z = (l.map fun e => f (k e)).sum := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons,List.count_cons,ih,List.map_cons,List.sum_cons]
        by_cases e : z=k a
        · simp [f,e,add_comm]
        simp [f,e,Ne.symm e]
    have h1 := b.sum (fun e => f e.1)
    simp only [graph,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      Prod.fst_swap,Prod.snd_swap] at h1
    rw [arc_ends ts f] at h1
    rw [count,count]
    exact (Nat.add_left_cancel h1).symm
  exact List.perm_iff_count.mpr hh

def interior (S : Finset ℂ) (w : List Arc) : Finset ℂ := by
  classical
  exact S \ (w.map Prod.fst).toFinset

theorem inside_iff : x ∈ interior S w ↔ x ∈ S ∧ x ∉ w.map Prod.fst := by
  classical
  simp [interior]

theorem interior_size (b : Balanced ts w) :
    S.card ≤ (interior S w).card + w.length ∧ (interior S w).card ≤ S.card := by
  classical
  have sub : (w.map Prod.fst).toFinset ⊆ S := by
    intro z hz
    obtain ⟨⟨x,y⟩,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact (b.side he).left
  have hh := Finset.card_sdiff_add_card_eq_card sub
  have hc := (w.map Prod.fst).toFinset_card_le
  rw [List.length_map] at hc
  unfold interior
  omega

theorem interior_fan (b : Balanced ts w) (hi : x ∈ interior S w)
    (ho : Occupied ts w x) : ∃ q, (x,q) ∈ arcs ts := by
  obtain ⟨q,hq⟩ := ho
  refine ⟨q,(List.mem_append.mp hq).resolve_right ?_⟩
  intro hh
  exact (inside_iff.mp hi).2 (b.ends.mem_iff.mpr
    (List.mem_map.mpr ⟨(q,x),(mem_flip _).mp hh,rfl⟩))

theorem interior_sum (b : Balanced ts w) (hi : x ∈ interior S w)
    {A : Type} [AddCommMonoid A] (f : Arc → A) (hf : ∀ e : Arc, e.1 ≠ x → f e=0) :
    ((arcs ts).map f).sum = ((arcs ts).map fun e => f e.swap).sum := by
  have h1 := b.sum f
  have no := (inside_iff.mp hi).2
  have no' := mt b.ends.mem_iff.mpr no
  have hz (k : Arc → Arc) (hn : x ∉ w.map (fun e => (k e).1)) :
      (w.map (fun e => f (k e))).sum=0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
    exact hf _ (fun hh => hn (List.mem_map.mpr ⟨e,he,hh⟩))
  simp only [graph,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    Prod.swap_swap] at h1
  rw [hz Prod.swap no',show (w.map f).sum=0 from hz id no,add_zero,add_zero] at h1
  exact h1

end GroemerDisks.Plane.Net
end

