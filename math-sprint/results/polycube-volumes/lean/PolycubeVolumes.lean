module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.Ring.Int

/-!
# An estimate for the number of layers smaller than a projection

The input is a finite set of integer lattice cubes. Two cubes sharing a
face are adjacent. A hole in a section at fixed y is a missing triple
whose x and z coordinates both occur in that section. The definition
does not assume rectangular layers, a bounded box, or a bound on defect.
-/

@[expose] public section

namespace PolycubeVolumes
open Finset

abbrev Cell := ℤ × ℤ × ℤ
abbrev Cells := Finset Cell

def Step (C : Cells) (p q : Cell) : Prop :=
  p ∈ C ∧ q ∈ C ∧
  (p.1 - q.1).natAbs + (p.2.1 - q.2.1).natAbs + (p.2.2 - q.2.2).natAbs = 1

def Connected (C : Cells) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, Relation.ReflTransGen (Step C) p q

def projection (C : Cells) : Finset (ℤ × ℤ) := C.image Prod.snd

def layer (C : Cells) (x : ℤ) : Finset (ℤ × ℤ) :=
  (C.filter fun p => p.1 = x).image Prod.snd

def incomplete (C : Cells) : Finset ℤ :=
  (C.image Prod.fst).filter fun x => layer C x ≠ projection C

def holesY (C : Cells) : Cells :=
  (C.biUnion fun p =>
    (C.filter fun q => p.2.1 = q.2.1).image fun q => (p.1, q.2)) \ C

def holesZ (C : Cells) : Cells :=
  (C.biUnion fun p =>
    (C.filter fun q => p.2.2 = q.2.2).image fun q => (p.1, q.2)) \ C

/-- A unit step preserves at least one of the two projected coordinates. -/
lemma Step.shares {C : Cells} {p q : Cell} (h : Step C p q) :
    p.2.1 = q.2.1 ∨ p.2.2 = q.2.2 := by
  have := h.2.2
  omega

/-- A coordinate outside both sets of holes admits propagation along a path. -/
lemma propagate {C : Cells} {x : ℤ} {p q : Cell}
    (hx : x ∉ (holesY C ∪ holesZ C).image Prod.fst)
    (hp : (x,p.2) ∈ C) (path : Relation.ReflTransGen (Step C) p q) :
    (x,q.2) ∈ C := by
  induction path with
  | refl => exact hp
  | @tail a b _ step ih =>
    by_contra hn
    apply hx
    refine mem_image.mpr ⟨(x,b.2), ?_, rfl⟩
    rcases step.shares with hy | hz
    · apply mem_union_left
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨(x,a.2), ih,
        mem_image.mpr ⟨b, mem_filter.mpr ⟨step.2.1, hy⟩, rfl⟩⟩, hn⟩
    · apply mem_union_right
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨(x,a.2), ih,
        mem_image.mpr ⟨b, mem_filter.mpr ⟨step.2.1, hz⟩, rfl⟩⟩, hn⟩

theorem incomplete_subset {C : Cells} (hc : Connected C) :
    incomplete C ⊆ (holesY C ∪ holesZ C).image Prod.fst := by
  intro x hx
  obtain ⟨hmem, hne⟩ := mem_filter.mp hx
  obtain ⟨p, hp, hpx⟩ := mem_image.mp hmem
  by_contra h
  apply hne
  apply Subset.antisymm
  · intro s hs
    obtain ⟨q, hq, eq⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨q, (mem_filter.mp hq).1, eq⟩
  · intro s hs
    obtain ⟨q, hq, eq⟩ := mem_image.mp hs
    have start : (x,p.2) ∈ C := by rw [← hpx]; exact hp
    exact mem_image.mpr ⟨(x,q.2), mem_filter.mpr
      ⟨propagate h start (hc p hp q hq), rfl⟩, eq⟩

/-- The estimate works for any numbers of missing triples. -/
theorem projection_bound {C : Cells} (hc : Connected C) :
    (incomplete C).card ≤ (holesY C).card + (holesZ C).card :=
  (card_le_card (incomplete_subset hc)).trans
    (card_image_le.trans (card_union_le _ _))

/-- The combinatorial assertion of Lemma 3, under the two hole bounds. -/
theorem at_most_two {C : Cells} (hc : Connected C)
    (hy : (holesY C).card ≤ 1) (hz : (holesZ C).card ≤ 1) :
    (incomplete C).card ≤ 2 := by
  have := projection_bound hc
  omega

theorem exists_full_layer {C : Cells} (hc : Connected C)
    (hy : (holesY C).card ≤ 1) (hz : (holesZ C).card ≤ 1)
    (hh : 3 ≤ (C.image Prod.fst).card) :
    ∃ x ∈ C.image Prod.fst, layer C x = projection C := by
  obtain ⟨x, hx, hnot⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (at_most_two hc hy hz) hh)
  exact ⟨x, hx, by
    by_contra hne
    exact hnot (mem_filter.mpr ⟨hx, hne⟩)⟩

end PolycubeVolumes
