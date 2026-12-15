import OddHulls

/-! A second elaboration of the target. Keep it separate from the proof files.
The unit-area divisor, admissibility, supremum, and trigonometric coefficient
are expanded here so that changes in those definitions can be detected. -/

open Filter Asymptotics Real MeasureTheory
open OddHulls

theorem checked_statement (k : ℕ) (hk : 5 ≤ k) (ho : Odd k) :
    (fun n : ℕ =>
      sSup {x : ℝ | ∃ S : Set Tile,
          (2 ≤ n ∧ Assembly k (n-2) S ∧ S.ncard = n ∧
            S.Pairwise (fun a b => Disjoint (interior (a.cell k)) (interior (b.cell k)))) ∧
          (volume (convexHull ℝ (⋃ u ∈ S, u.cell k))).toReal /
            ((k:ℝ) * tan (π/k) / 4) = x} -
        ((cos (π/(2*k)))^2 * cot (π/k) * cot (π/(2*k)) / (k:ℝ)^2) * (n:ℝ)^2)
      =O[atTop] (fun n : ℕ => (n:ℝ)) :=
  OddHulls.asymptotic hk ho

#print OddHulls.Tile.vertex
#print OddHulls.Tile.center
#print OddHulls.Tile.across
#print OddHulls.Assembly
#check OddHulls.asymptotic
#print axioms OddHulls.maximum_upper
#print axioms OddHulls.maximum_lower
#print axioms OddHulls.legal_patch
#print axioms OddHulls.asymptotic
#print axioms checked_statement
