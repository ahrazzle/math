module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Scalar estimates for the seven-segment finite comparison. -/
@[expose] public section
namespace GoriSeven

/-- Squared norm after a single correction, multiplied by w². -/
theorem single {N w b : ℝ} (hw : 0 ≤ w) (h : (N-30)*w ≤ b^2) :
    w^2*N - 2*w*b*b + w*b^2 ≤ 30*w^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left h hw]

/-- Two-dimensional projection, with the denominator cleared. -/
theorem projection (a d r b c : ℝ) :
    let D := a*d-r^2
    let u := r*c-d*b
    let v := r*b-a*c
    a*u^2+2*r*u*v+d*v^2 = -D*(b*u+c*v) := by
  dsimp
  ring

theorem pair {N a d r b c : ℝ} (hD : 0 < a*d-r^2) :
    let D := a*d-r^2
    let u := r*c-d*b
    let v := r*b-a*c
    (N-30)*D ≤ -(b*u+c*v) →
    D^2*N + 2*D*(b*u+c*v) + (a*u^2+2*r*u*v+d*v^2) ≤ 30*D^2 := by
  intro D u v h
  have hp : a*u^2+2*r*u*v+d*v^2 = -D*(b*u+c*v) := projection a d r b c
  have h0 : 0 ≤ D := hD.le
  nlinarith only [mul_le_mul_of_nonneg_left h h0, hp]

/-- Bound one of the three pairs of principal sines. -/
theorem principal {x y u v z : ℝ} (hx : x^2+u^2=1) (hy : y^2+v^2=1)
    (hz : z ≤ x*y) : u*v ≤ 1-z := by
  nlinarith [sq_nonneg (x-y), sq_nonneg (u-v)]

/-- The separate bounds on the zero, one and remaining normal components
give an absolute evaluation at most sqrt 30. -/
theorem plane {a s b z h : ℝ}
    (ha : 10000*a^2 ≤ 547^2) (hs : 1000000*s^2 ≤ 7^2)
    (hb : 10000*b^2 ≤ 547^2) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h0 : 0 ≤ h) (he : h ≤ a*z+s+b*(1-z)) :
    h^2 ≤ 30 := by
  have h₁ : 100*a ≤ 547 := by nlinarith
  have h₂ : 1000*s ≤ 7 := by nlinarith
  have h₃ : 100*b ≤ 547 := by nlinarith
  have hh : 1000*h ≤ 5477 := by
    linarith [mul_le_mul_of_nonneg_right h₁ hz,
      mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hz')]
  nlinarith [mul_le_mul_of_nonneg_right hh h0]

theorem cubic : (1509/50 : ℝ)^3-35*(1509/50 : ℝ)^2+147*(1509/50 : ℝ)-49 < 0 := by
  norm_num

theorem nearby {G R X : ℝ} (hx : 1509 ≤ 50*X) (hr : 500*R^6 ≤ 503*G^6) :
    30*R^6 ≤ X*G^6 := by
  linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ G^6 by nlinarith [sq_nonneg (G^3)])]

theorem nearby_four {G R X : ℝ} (hx : 1509 ≤ 50*X) (hr : 500*R^8 ≤ 503*G^8) :
    30*R^8 ≤ X*G^8 := by
  linarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ G^8 by nlinarith [sq_nonneg (G^4)])]

end GoriSeven

