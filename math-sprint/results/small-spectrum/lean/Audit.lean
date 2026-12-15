module
import SmallSpectrum
open SmallSpectrum

-- Restate the finite obstruction with the entire row visible.
theorem checked_69 (x y h s : ℕ) (hx : 2 ≤ x) (hy : x ≤ y) (hh : y ≤ h)
    (hp : 69 + s = x*y*h) :
    let a := min x 10
    let b := min y 10
    ¬ ((s=4 ∧ 3 ≤ b) ∨ (s=5 ∧ a ≤ 3) ∨
      (s=6 ∧ ((a=2 ∧ b ≤ 4) ∨ (a=3 ∧ b=3))) ∨
      (s=7 ∧ ((a=2 ∧ b=3) ∨ (a=2 ∧ b=5) ∨ (a=3 ∧ b=3))) ∨
      (s=8 ∧ a=2 ∧ b=3) ∨ (s=9 ∧ a=2 ∧ b=4)) :=
  no_cap_69 hx hy hh hp

#print axioms checked_69
#print axioms SmallSpectrum.missing_sides
#print axioms SmallSpectrum.side_variation
#print axioms SmallSpectrum.full_layer
#print axioms SmallSpectrum.tip_budget
#print axioms SmallSpectrum.two_planes
#print axioms SmallSpectrum.corner_excluded
#print axioms SmallSpectrum.truncate
#print axioms SmallSpectrum.cap14
#print axioms SmallSpectrum.cap16
#print axioms SmallSpectrum.cap17
#print axioms SmallSpectrum.cap19
#print axioms SmallSpectrum.templates14
#print axioms SmallSpectrum.templates16
#print axioms SmallSpectrum.templates17
#print axioms SmallSpectrum.templates19
#print axioms SmallSpectrum.obstruction14
#print axioms SmallSpectrum.obstruction16
#print axioms SmallSpectrum.obstruction17
#print axioms SmallSpectrum.obstruction19
#print axioms SmallSpectrum.before17
#print axioms SmallSpectrum.before19
#print axioms SmallSpectrum.no_cap_69
#print axioms SmallSpectrum.no_cap_82

#print axioms SmallSpectrum.uneven_stack
#print axioms SmallSpectrum.mixed_gain
#print axioms SmallSpectrum.uneven_cost
#print axioms Scalar69.checked
