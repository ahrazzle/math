module
import GoriSix

open GoriSix

-- Statement of the normal-form implication with the quartic expanded.
theorem reviewed {a b c d z D E U F W : ℝ} (ha : 0 < a) (hd : 0 ≤ D) (hE : 0 < E)
    (hn : a^2+b^2+c^2+d^2+z^2+D=E)
    (hu : 0 ≤ U) (hMac : 100*U ≤ 9*E^2)
    (hroot : F^2+U=E*F) (hl : E ≤ 2*F)
    (hw : 0 ≤ W)
    (hp : -2*((a*b-c*d)*(a*c-b*d)*(a*d-b*c)) ≤ W) :
    let B := D*E + (6*(a*z/2)^2+(a*b)^2+(a*c)^2+(a*d)^2+(b*c)^2+(c*d)^2+(b*d)^2 -
         2*((a*z/2)^2+a*b*c*d)) - U
    let L := D*U+W
    0 ≤ B → (9*E*B ≥ 10*L ∨ 9*E*(E*B-L) ≥ 10*U*B) → a^2 ≤ F :=
  fun hb hc => bound ha hd hE hn hu hMac hroot hl hw hp hb hc

#print axioms GoriSix.root_bound
#print axioms GoriSix.evaluate
#print axioms GoriSix.residual
#print axioms GoriSix.comass
#print axioms GoriSix.pfaffian
#print axioms GoriSix.midpoint
#print axioms GoriSix.bound
#print axioms GoriSix.frequency
#print axioms reviewed
