module
public import GroemerDisks.Patch
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def darts (ts : List (Panel S h)) (w : List Arc) := (graph ts w).toFinset
@[simp] theorem mem_darts {e : Arc} : e ∈ darts ts w ↔ e ∈ graph ts w := List.mem_toFinset

theorem Balanced.darts_card (b : Balanced ts w) :
    (darts ts w).card=3*ts.length+w.length := by
  rw [darts,List.toFinset_card_of_nodup b.unique,graph,List.length_append,arc_length,List.length_map]

theorem Balanced.even (b : Balanced ts w) : ∃ k, 3*ts.length+w.length=2*k := by
  obtain ⟨d,u⟩ := direction S
  let X := darts ts w
  let f := fun e : Arc => dot d e.1 < dot d e.2
  have hn : ∀ e ∈ X, ¬f e ↔ f e.swap := by
    intro e he
    have hh := b.real e (mem_darts.mp he)
    have heq := u _ hh.left _ hh.right hh.ne
    unfold f
    simp only [Prod.fst_swap,Prod.snd_swap]
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) heq.symm,fun h => h.not_gt⟩
  have he : X.filter (fun e => ¬f e) = (X.filter f).image Prod.swap := by
    ext e
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨he,h⟩
      exact ⟨e.swap,mem_filter.mpr ⟨mem_darts.mpr (b.flip _ (mem_darts.mp he)),
        (hn e he).mp h⟩,Prod.swap_swap _⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨hz,hf⟩ := mem_filter.mp hz
    have hm := mem_darts.mpr (b.flip _ (mem_darts.mp hz))
    exact ⟨hm,(hn _ hm).mpr (by simpa only [Prod.swap_swap] using hf)⟩
  refine ⟨(X.filter f).card,?_⟩
  have h1 := card_filter_add_card_filter_not (s:=X) f
  rw [he,card_image_of_injective _ Prod.swap_injective] at h1
  rw [← b.darts_card,two_mul]
  exact h1.symm

def Price (U : Finset ℂ) (ts : List (Panel S h)) (w : List Arc) (b : ℕ) :=
  2*b+3*ts.length+w.length+6 = 6*U.card

theorem Patch.price (a : Patch U ts w) (hn : U.Nonempty) :
    ∃ b, Price U ts w b := by
  obtain ⟨k,hk,_⟩ := a.budget hn
  obtain ⟨e,he⟩ := a.bal.even
  exact ⟨3*U.card-e-3,by unfold Price; omega⟩

def breaks (ts : List (Panel S h)) (w : List Arc) (f : ℂ → ℂ) :=
  (darts ts w).filter fun e => f e.1 ≠ f e.2

/-- Identifying two different colors loses at most one color and eliminates
at least the two orientations of one disagreeing edge. -/
theorem Patch.colors (a : Patch U ts w) (f : ℂ → ℂ) :
    2*(U.image f).card + ts.length + w.length ≤
      2*U.card + (breaks ts w f).card := by
  by_cases h : Mono (graph ts w) f
  · exact (a.chi f h).trans (Nat.le_add_right _ _)
  unfold Mono at h
  push Not at h
  obtain ⟨e,he,hn⟩ := h
  let u := fun x => if x=f e.1 then f e.2 else x
  let g := u ∘ f
  have card : (U.image f).card ≤ (U.image g).card + 1 := by
    have sub : U.image f ⊆ insert (f e.1) (U.image g) := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      by_cases hp' : f p=f e.1
      · exact mem_insert.mpr (.inl hp')
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨_,hp,by simp [g,u,hp']⟩))
    exact (card_le_card sub).trans (card_insert_le ..)
  have h1 : e ∈ breaks ts w f := mem_filter.mpr ⟨mem_darts.mpr he,hn⟩
  have h2 : e.swap ∈ (breaks ts w f).erase e := by
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_darts.mpr (a.bal.flip e he),hn.symm⟩⟩
    exact fun hh => (a.bal.real e he).ne.symm (congrArg Prod.fst hh)
  have eq : g e.1=g e.2 := by simp [g,u,hn.symm]
  have sub : breaks ts w g ⊆ ((breaks ts w f).erase e).erase e.swap := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨hz,?_⟩⟩⟩
    · rintro rfl; exact hz' eq.symm
    · rintro rfl; exact hz' eq
    intro hh
    exact hz' (congrArg u hh)
  have loss : (breaks ts w g).card+2 ≤ (breaks ts w f).card := by
    have := card_le_card sub
    have := card_erase_add_one h1
    have := card_erase_add_one h2
    omega
  have := a.colors g
  omega
termination_by (breaks ts w f).card
decreasing_by exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) loss

end GroemerDisks.Plane.Net
end

