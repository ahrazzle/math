module
import GoriSeven
import Mathlib.Analysis.Real.Sqrt

-- In this statement b is the norm on the last two components.
theorem reviewed {a s b z h : ℝ}
    (ha : 10000*a^2 ≤ 547^2) (hs : 1000000*s^2 ≤ 7^2)
    (hb : 30000*b^2 ≤ 547^2) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h0 : 0 ≤ h) (he : h ≤ a*z+s+(Real.sqrt 3*b)*(1-z)) :
    h^2 ≤ 30 := by
  apply GoriSeven.plane ha hs _ hz hz' h0 he
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

#print axioms GoriSeven.single
#print axioms GoriSeven.projection
#print axioms GoriSeven.pair
#print axioms GoriSeven.principal
#print axioms GoriSeven.plane
#print axioms GoriSeven.cubic
#print axioms GoriSeven.nearby
#print axioms GoriSeven.nearby_four
#print axioms reviewed

