module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Algebra for the three-form estimate in the manuscript.
The hypotheses concern the normal form at a maximizing three-plane.
The enumeration and geometric reduction are separate. -/
@[expose] public section
namespace GoriSix

/-- Six-variable Maclaurin input, larger root. -/
theorem root_bound {E U F : ℝ} (hE : 0 < E) (hU : 100*U ≤ 9*E^2)
    (hr : F^2+U=E*F) (hl : E ≤ 2*F) : 9*E ≤ 10*F := by
  by_contra! h
  have h₁ : 0 < 10*F-E := by linarith
  nlinarith [mul_pos (sub_pos.mpr h) h₁]

/-- Either polynomial certificate yields the same inequality. -/
theorem evaluate {E U F B L : ℝ} (hE : 0 < E) (hU : 0 ≤ U)
    (hr : F^2+U=E*F) (hf : 9*E ≤ 10*F) (hb : 0 ≤ B)
    (cert : 9*E*B ≥ 10*L ∨ 9*E*(E*B-L) ≥ 10*U*B) : L ≤ F*B := by
  have hF : 0 < F := by linarith
  rcases cert with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hf hb]
  · have hx : 0 ≤ E-F := by
      by_contra! hn
      nlinarith [mul_neg_of_pos_of_neg hF hn]
    have hw : 9*E*(E-F) ≤ 10*U := by
      nlinarith [mul_le_mul_of_nonneg_right hf hx]
    have ha : 9*E*(E-F)*B ≤ 10*U*B := mul_le_mul_of_nonneg_right hw hb
    apply le_of_mul_le_mul_left _ (show 0 < 9*E by linarith)
    linarith

/-- At a hypothetical violation Y>F, the residual terms are bounded
by the positive-part upper estimate W of twice the Pfaffian. -/
theorem residual {Y S R T F W : ℝ} (hs : 0 ≤ S) (hr : 0 ≤ R)
    (hf : 0 < F) (hy : F < Y) (hsY : S ≤ Y) (hw : 0 ≤ W)
    (hp : 2*(Y*R-(Y+S)*T+T^2/Y) ≤ W) : F*(R-2*T) ≤ W := by
  have hy0 : 0 < Y := by linarith
  have hn := div_nonneg (sq_nonneg T) hy0.le
  have hh : (Y+S)*(R-2*T) ≤ W := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsY) hr]
  by_cases hu : R-2*T ≤ 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hf.le hu) hw
  · exact le_trans (mul_le_mul_of_nonneg_right (show F ≤ Y+S by linarith)
      (le_of_not_ge hu)) hh

/-- Comass estimate in scalar normal form. N is the squared norm,
D the sum of omitted monomials, and H is P minus twice kappa. -/
theorem comass {Y S Z R T N D E U F H W : ℝ}
    (hs : 0 ≤ S) (hz : 0 ≤ Z) (hr : 0 ≤ R)
    (hn : N=Y+S+Z) (hd : 0 ≤ D) (he : N+D=E)
    (hE : 0 < E) (hu : 0 ≤ U) (hMac : 100*U ≤ 9*E^2)
    (hroot : F^2+U=E*F) (hl : E ≤ 2*F)
    (hh : H=Y*(N-Y)+R-2*T) (hw : 0 ≤ W)
    (hp : 2*(Y*R-(Y+S)*T+T^2/Y) ≤ W)
    (hb : 0 ≤ D*E+H-U)
    (hc : 9*E*(D*E+H-U) ≥ 10*(D*U+W) ∨
      9*E*(E*(D*E+H-U)-(D*U+W)) ≥ 10*U*(D*E+H-U)) : Y ≤ F := by
  have hf := root_bound hE hMac hroot hl
  have ev := evaluate hE hu hroot hf hb hc
  have hF : 0 < F := by linarith
  by_contra! hy
  have r := residual hs hr hF hy (show S ≤ Y by linarith) hw hp
  have e : U-D*F = F*(N-F) := by
    rw [← he] at hroot
    linarith
  have g : F*(N-F) > Y*(N-Y) := by
    nlinarith [mul_pos (show 0 < Y-F by linarith) (show 0 < F+Y-N by linarith)]
  have k : F*(U-D*F) ≤ F*H-W := by
    linarith [congrArg (fun a : ℝ => D*a) hroot]
  rw [e] at k
  rw [hh] at k
  linarith [mul_lt_mul_of_pos_left g hF]

/-- Direct expansion of the skew-block Pfaffian. -/
theorem pfaffian (a b c d : ℝ) (ha : 0 < a) :
    -((a*b-c*d)*(a*c-b*d)*(a*d-b*c)) =
    a^2*(b^2*c^2+b^2*d^2+c^2*d^2) -
      (a^2+(b^2+c^2+d^2))*(a*b*c*d)+(a*b*c*d)^2/a^2 := by
  have h : (a*b*c*d)^2/a^2 = (b*c*d)^2 := by
    apply (div_eq_iff (pow_ne_zero 2 ha.ne')).2
    ring
  rw [h]
  ring

theorem midpoint {x y z : ℝ} (h : x*y=z^2) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*z ≤ x+y := by
  by_contra! hn
  nlinarith [sq_nonneg (x-y), mul_pos (show 0 < 2*z-(x+y) by linarith)
    (show 0 < 2*z+(x+y) by linarith)]


/-- In the normal form, the squared norm of the wedge map. -/
noncomputable def wedgeNorm (a b c d z : ℝ) :=
  6*(a*z/2)^2 + (a*b)^2+(a*c)^2+(a*d)^2+(b*c)^2+(c*d)^2+(b*d)^2

noncomputable def invariant (a b c d z : ℝ) := wedgeNorm a b c d z -
  2*((a*z/2)^2+a*b*c*d)

/-- Direct version of the bound with the five normal coefficients. -/
theorem bound {a b c d z D E U F W : ℝ}
    (ha : 0 < a) (hd : 0 ≤ D) (hE : 0 < E)
    (hn : a^2+b^2+c^2+d^2+z^2+D=E)
    (hu : 0 ≤ U) (hMac : 100*U ≤ 9*E^2)
    (hroot : F^2+U=E*F) (hl : E ≤ 2*F)
    (hw : 0 ≤ W)
    (hp : -2*((a*b-c*d)*(a*c-b*d)*(a*d-b*c)) ≤ W)
    (hb : 0 ≤ D*E+invariant a b c d z-U)
    (hc : 9*E*(D*E+invariant a b c d z-U) ≥ 10*(D*U+W) ∨
      9*E*(E*(D*E+invariant a b c d z-U)-(D*U+W)) ≥
        10*U*(D*E+invariant a b c d z-U)) : a^2 ≤ F := by
  apply comass (S:=b^2+c^2+d^2) (Z:=z^2)
    (R:=b^2*c^2+b^2*d^2+c^2*d^2) (T:=a*b*c*d)
    (N:=a^2+b^2+c^2+d^2+z^2) _ (sq_nonneg z) _ _ hd hn hE hu hMac hroot hl _
    hw _ hb hc
  · exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  · exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · ring
  · unfold invariant wedgeNorm
    ring
  · rw [← pfaffian a b c d ha]
    linarith

/-- The quadratic for the three-dimensional benchmark follows from
the imaginary part of the six-factor product. -/
theorem frequency {e₁ e₃ e₅ t : ℝ} (ht : 0 < t)
    (hi : e₁*t^5-e₃*t^3+e₅*t=0) :
    (e₁*t^2)^2 + e₁*e₅ = e₃*(e₁*t^2) := by
  have h : e₁*t^4-e₃*t^2+e₅=0 := by
    apply mul_right_cancel₀ ht.ne'
    linarith
  linarith [congrArg (fun x : ℝ => e₁*x) h]

end GoriSix
