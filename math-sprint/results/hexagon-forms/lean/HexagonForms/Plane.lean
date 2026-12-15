module
public import HexagonForms.Wedge

/-! A Bezout functional on the first triple recovers an integral basis. -/
@[expose] public section
namespace HexagonForms

set_option maxHeartbeats 2600000

def coeff (f : T) (p q : Q) := eval f (right (wedge p q))

private def cov (f : T) (r : Q) : Q :=
  ⟨-f.t*r.y-f.a*r.u-f.b*r.v,
   f.t*r.x-f.b*r.u-(f.b-f.a)*r.v,
   f.a*r.x+f.b*r.y-f.t*r.v,
   f.b*r.x+(f.b-f.a)*r.y+f.t*r.u⟩

private def recover (d : W) (z : Q) : Q :=
  ⟨d.x*z.y+d.y*z.u+d.z*z.v,
   -d.x*z.x+d.u*z.u+d.v*z.v,
   -d.y*z.x-d.u*z.y+d.w*z.v,
   -d.z*z.x-d.v*z.y-d.w*z.u⟩

private theorem rec_formula (f : T) (p q r : Q) :
    lin p q (coeff f r q) (coeff f p r) = recover (wedge p q) (cov f r) := by
  rw [lin_scale]
  ext <;> dsimp [coeff,eval,right,wedge,recover,cov] <;> ring

theorem change_minors (p q : Q) (a b c d : ℤ) :
    wedge (lin p q a b) (lin p q c d) =
      let w := wedge p q
      let k := a*d-b*c
      ⟨k*w.x,k*w.y,k*w.z,k*w.u,k*w.v,k*w.w⟩ := by
  rw [lin_scale,lin_scale]
  ext <;> dsimp [wedge] <;> ring

theorem change_one {a b c d : ℤ} (p q : Q) (det : a*d-b*c=1) :
    wedge (lin p q a b) (lin p q c d) = wedge p q := by
  rw [change_minors]
  simp [det]

theorem coordinates {p q r s : Q} (pr : Prim (right (wedge p q)))
    (he : wedge p q = wedge r s) :
    ∃ a b c d : ℤ, a*d-b*c=1 ∧ lin p q a b=r ∧ lin p q c d=s := by
  obtain ⟨f,hf⟩ := pr
  have g : coeff f r s = 1 := by unfold coeff; rw [← he]; exact hf
  have diag (z : Q) : coeff f z z = 0 := by dsimp [coeff,eval,right,wedge]; ring
  have a : lin p q (coeff f r q) (coeff f p r) = r := by
    rw [rec_formula,he,← rec_formula,g,diag,lin_scale]
    simp
  have b : lin p q (coeff f s q) (coeff f p s) = s := by
    rw [rec_formula,he,← rec_formula,g,diag,lin_scale]
    simp
  refine ⟨_,_,_,_,?_,a,b⟩
  have h (i j k l : ℤ) :
      coeff f (lin p q i j) (lin p q k l) = (i*l-j*k)*coeff f p q := by
    unfold coeff
    rw [change_minors]
    dsimp [eval,right]; ring
  change coeff f p q = 1 at hf
  have hh := h (coeff f r q) (coeff f p r) (coeff f s q) (coeff f p s)
  rw [a,b,g,hf,mul_one] at hh
  exact hh.symm

end HexagonForms
