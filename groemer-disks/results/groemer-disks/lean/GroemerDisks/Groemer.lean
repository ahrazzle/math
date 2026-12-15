module
public import GroemerDisks.Tiling
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

/-- A geometric tiling of the actual convex hull. The index relation may
include cyclic permutations, which describe the very same closed set. -/
def Tiled (S : Finset ℂ) : Prop :=
  ∃ T : ℂ → ℂ → ℂ → Prop,
    (∀ p q r, T p q r → 0 < orient p q r ∧ dist p q = 2 ∧ dist q r = 2 ∧ dist r p = 2) ∧
    (∀ x, x ∈ S ↔ ∃ p q r, T p q r ∧ x ∈ corners3 p q r) ∧
    (∀ x, x ∈ convexHull ℝ (↑S : Set ℂ) ↔ ∃ p q r, T p q r ∧
      x ∈ convexHull ℝ (corners3 p q r)) ∧
    (∀ p q r a b c, T p q r → T a b c →
      convexHull ℝ (corners3 p q r) ∩ convexHull ℝ (corners3 a b c) =
        convexHull ℝ (corners3 p q r ∩ corners3 a b c))

theorem Cell.subset (f : Cell S h p q r) : corners3 p q r ⊆ (↑S : Set ℂ) := by
  intro x hx
  rcases hx with e|e|e
  · exact e.symm ▸ f.first
  · exact e.symm ▸ f.second
  · exact (show x=r from e).symm ▸ f.third

theorem unit_edge {k : ℕ} (c : Complete ts) (i : Ideal ts k) (f : Cell S h p q r) :
    dist p q = 2 := by
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp (c.cover f)
  have ht := i.2.2 a ha
  rw [unitTriangle,a.ueq,a.veq,a.weq] at ht
  rw [dist_comm,dist_eq_norm]
  simp only [Panel.arcs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2

theorem UnitMesh.tiles {k : ℕ} (hm : UnitMesh S k) (hl : k+2 < 2*S.card) :
    Tiled S := by
  obtain ⟨h,ts,g,c,i⟩ := hm
  have he := c.euler g (Finset.card_pos.mp (by omega))
  rw [i.1] at he
  obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos (show 0 < ts.length by omega)
  refine ⟨Cell S h,fun p q r f => ⟨f.pos,unit_edge c i f,unit_edge c i f.cycle,
    unit_edge c i f.cycle.cycle⟩,?_,?_,fun _ _ _ _ _ _ f d => f.intersection g d⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨a,b,c,d,hx'⟩ := cell_cover g t.cell (subset_convexHull ℝ (↑S : Set ℂ) hx)
      exact ⟨a,b,c,d,d.no_extra g hx hx'⟩
    rintro ⟨p,q,r,f,hx⟩
    exact f.subset hx
  intro x
  refine ⟨cell_cover g t.cell,?_⟩
  rintro ⟨p,q,r,f,hx⟩
  exact convexHull_mono f.subset hx

theorem step_room {n : ℕ} (hn : 3 ≤ n) : bestSteps n+2 < 2*n := by
  rcases hn.eq_or_lt with e|e
  · have := (small_steps (n:=n) (by omega) (by omega)).1
    omega
  have hi : threshold n ≤ n := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show n+3 ≤ threshold n+2 by omega) 2
    have hl := (threshold_bounds (n:=n) (by omega)).1
    have hr : 12*n ≤ (n+3)^2+3 := by
      have hf : 6*n ≤ n^2+9 := by
        have ht : 6*(n:ℤ) ≤ (n:ℤ)^2+9 := by nlinarith [sq_nonneg ((n:ℤ)-3)]
        exact_mod_cast ht
      nlinarith
    omega
  unfold bestSteps
  split <;> omega

/-- Every configuration attaining the proposed area, or doing better,
must tile its convex hull by equilateral triangles of side two. -/
theorem geometric_rigidity (hs : separated S) (hn : 3 ≤ S.card)
    (hv : objective S ≤ candidate S.card (bestSteps S.card)+π) :
    objective S = candidate S.card (bestSteps S.card)+π ∧
    hullLength S = 2*(bestSteps S.card:ℝ) ∧ Tiled S := by
  obtain ⟨he,hiff⟩ := all_sites hs (by omega)
  have hh := le_antisymm hv he
  have hm := hiff.mp hh
  refine ⟨hh,?_,hm.tiles (step_room hn)⟩
  obtain ⟨_,_,_,_,hi⟩ := hm
  exact hi.2.1

end GroemerDisks.Plane.Net
end

