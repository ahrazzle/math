module
public import GroemerDisks.Colors
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Within (I : Finset ℂ) (e : Arc) : Prop := e.1 ∈ I ∧ e.2 ∈ I
def innerWord (I : Finset ℂ) (l : List Arc) := l.filter fun e => decide (Within I e)

@[simp] theorem mem_inner {e : Arc} : e ∈ innerWord I w ↔ e ∈ w ∧ Within I e := by
  simp [innerWord]
theorem flip_within (e : Arc) : Within I e.swap ↔ Within I e := by simp [Within,and_comm]

def Inside (I : Finset ℂ) (ts : List (Panel S h)) :=
  ∀ e ∈ arcs ts, Within I e

theorem graph_inner (hi : Inside I ts) (w : List Arc) :
    graph ts (innerWord I w) = innerWord I (graph ts w) := by
  have h1 : innerWord I (arcs ts) = arcs ts :=
    List.filter_eq_self.mpr (fun e he => decide_eq_true (hi e he))
  have h2 : (innerWord I w).map Prod.swap = innerWord I (w.map Prod.swap) := by
    induction w with
    | nil => rfl
    | cons e l ih =>
      by_cases he : Within I e
      · simp [innerWord,flip_within,he] at ih ⊢; exact ih
      simp [innerWord,flip_within,he] at ih ⊢; exact ih
  rw [graph,graph,h2]
  unfold innerWord at *
  rw [List.filter_append,h1]

theorem extend_colors (f : ℂ → ℂ) (hi : I ⊆ U) :
    ∃ g : ℂ → ℂ, (∀ x ∈ I, g x=f x) ∧
      (U.image g).card + I.card = (I.image f).card + U.card := by
  classical
  suffices h : ∀ A : Finset ℂ, Disjoint I A → ∃ g : ℂ → ℂ, (∀ x ∈ I, g x=f x) ∧
      ((I ∪ A).image g).card = (I.image f).card + A.card by
    obtain ⟨g,hg,hc⟩ := h (U \ I) (disjoint_sdiff_self_right)
    rw [union_sdiff_of_subset hi] at hc
    exact ⟨g,hg,by have := card_sdiff_add_card_eq_card hi; omega⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨f,fun _ _ => rfl,by simp⟩
  | @insert x A hx ih =>
    intro hd
    rw [disjoint_insert_right] at hd
    obtain ⟨g,hg,hc⟩ := ih hd.2
    obtain ⟨z,hz⟩ := ((I ∪ A).image g).exists_notMem
    let g' := fun y => if y=x then z else g y
    have he (y) (hy : y ∈ I ∪ A) : g' y=g y := by
      have hne : y ≠ x := by rintro rfl; simp [hd.1,hx] at hy
      simp [g',hne]
    refine ⟨g',fun y hy => (he y (mem_union_left _ hy)).trans (hg _ hy),?_⟩
    rw [union_insert,image_insert,show g' x=z by simp [g'],image_congr he,
      card_insert_of_notMem hz,card_insert_of_notMem hx,hc,add_assoc]

/-- Once all triangles touching discarded sites are gone, restrict to
the internal graph. The discarded edges pay for all extra colors. -/
theorem Patch.restrict (a : Patch U ts w) (hi : I ⊆ U) (ht : Inside I ts) :
    Patch I ts (innerWord I w) := by
  have eq := graph_inner ht w
  have bn : Balanced ts (innerWord I w) := by
    constructor
    · rw [eq]; exact a.bal.unique.filter _
    · rw [eq]
      intro e he
      obtain ⟨he,hh⟩ := mem_inner.mp he
      exact mem_inner.mpr ⟨a.bal.flip _ he,(flip_within _).mpr hh⟩
    rw [eq]
    exact fun e he => a.bal.real _ (mem_inner.mp he).1
  refine ⟨bn,hi.trans a.sub,?_,?_⟩
  · rw [eq]; exact fun e he => (mem_inner.mp he).2.1
  intro f hf
  obtain ⟨g,hg,hc⟩ := extend_colors f hi
  have dis : Disjoint (breaks ts w g) (darts ts (innerWord I w)) := by
    apply disjoint_left.mpr
    intro e he hd
    have hid := mem_darts.mp hd
    have hm := hf e hid
    rw [eq] at hid
    obtain ⟨_,hp,hq⟩ := mem_inner.mp hid
    exact (mem_filter.mp he).2 (by rw [hg _ hp,hg _ hq,hm])
  have sub : breaks ts w g ∪ darts ts (innerWord I w) ⊆ darts ts w := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact (mem_filter.mp h).1
    rw [mem_darts,eq,mem_inner] at h
    exact mem_darts.mpr h.1
  have hh := card_le_card sub
  rw [card_union_of_disjoint dis,bn.darts_card,a.bal.darts_card] at hh
  have := a.colors g
  omega

end GroemerDisks.Plane.Net
end

