module
import MissingVolume
open MissingVolume Finset

/-- Independent statement of the discrete width estimate, with no
abbreviations for concavity, majors, gain or missing sides. -/
theorem checked_missing_sides (F : ℕ → ℝ) (s : ℕ → ℤ) (h : ℕ) (M : ℤ)
    (hc : ∀ i j k l : ℕ, i ≤ k → k ≤ j → i ≤ l → l ≤ j → j ≤ h → k+l=i+j →
      F i + F j ≤ F k + F l)
    (hm : ∀ i < h, (s i : ℝ) ≤ F i ∧ (s i : ℝ) ≤ F (i+1))
    (hu : ∀ i < h, s i ≤ M) (attains : ∃ i < h, s i = M) :
    (∑ i ∈ range h, if s i < M then (1 : ℝ) else 0) ≤
      ∑ i ∈ range h, (F i + F (i+1) - 2 * s i) :=
  missing_sides hc hm hu attains

theorem checked_parameters (n : ℕ) (hn : 12 ≤ n) :
    ((∃ h : ℕ, 4 ≤ h ∧ n+4 = 4*h) ∨
     (∃ h : ℕ, 5 ≤ h ∧ n+6 = 4*h) ∨
     (∃ a b : ℕ, 2 ≤ a ∧ 3 ≤ b ∧ n+3 = 2*(a*b)) ∨
     (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ n+5 = 2*(a*b)) ∨
     (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ n+4 = 3*(a*b))) ↔
      ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
        n+3 = 2*p ∧ n+5 = 4*q ∧ n+4 = 3*r :=
  parameter_iff hn

#print MissingVolume.endLoss
#print axioms MissingVolume.missing_sides
#print axioms checked_missing_sides
#print axioms MissingVolume.side_variation
#print axioms MissingVolume.five_missing
#print axioms MissingVolume.exceptional_bounds
#print axioms MissingVolume.first_exception
#print axioms MissingVolume.parameter_iff
#print axioms checked_parameters
#print axioms MissingVolume.no_three_factors
#print axioms MissingVolume.constant_width
#print axioms MissingVolume.same_end
#print axioms MissingVolume.opposite_ends
#print axioms MissingVolume.two_layers
