module
public import HexagonForms.Algebra

/-! Integral inversion of a decomposable system of six minors. -/
@[expose] public section
namespace HexagonForms

set_option maxHeartbeats 1800000

@[ext] structure W where
  x : ℤ
  y : ℤ
  z : ℤ
  u : ℤ
  v : ℤ
  w : ℤ

def wedge (p q : Q) : W :=
  ⟨p.x*q.y-p.y*q.x,p.x*q.u-p.u*q.x,p.x*q.v-p.v*q.x,
   p.y*q.u-p.u*q.y,p.y*q.v-p.v*q.y,p.u*q.v-p.v*q.u⟩
def pf (d : W) := d.x*d.w - d.y*d.v + d.z*d.u
def right (d : W) : T := ⟨d.x+d.w,d.y-d.v,d.z+d.u+d.v⟩
def left (d : W) : T := ⟨d.x-d.w,d.y+d.u+d.v,d.z-d.u⟩

theorem bez (x y : ℤ) :
    ∃ d a b l m : ℤ, x = d*a ∧ y = d*b ∧ l*a+m*b=1 := by
  by_cases h : x.gcd y = 0
  · obtain ⟨hx,hy⟩ := Int.gcd_eq_zero_iff.mp h
    exact ⟨0,1,0,1,0,by omega,by omega,by decide⟩
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
  refine ⟨_,a,b,x.gcdA y,x.gcdB y,ha,hb,?_⟩
  apply mul_left_cancel₀ (show (x.gcd y : ℤ) ≠ 0 by omega)
  calc
    _ = (↑(x.gcd y)*a)*x.gcdA y + (↑(x.gcd y)*b)*x.gcdB y := by ring
    _ = _ := by rw [← ha,← hb,mul_one,← Int.gcd_eq_gcd_ab]

theorem bez_three (a b c : ℤ) :
    ∃ d x y z l m n : ℤ, a=d*x ∧ b=d*y ∧ c=d*z ∧ l*x+m*y+n*z=1 := by
  obtain ⟨e,x,y,l,m,ha,hb,h⟩ := bez a b
  obtain ⟨d,v,z,k,n,he,hc,g⟩ := bez e c
  refine ⟨d,v*x,v*y,z,k*l,k*m,n,by rw [ha,he,mul_assoc],by rw [hb,he,mul_assoc],hc,?_⟩
  linear_combination k*v*h + g

theorem wedge_exists (e : W) (h : pf e = 0) : ∃ p q, wedge p q = e := by
  obtain ⟨d,x,y,z,l,m,n,A,B,C,U⟩ := bez_three e.x e.y e.z
  by_cases hd : d = 0
  · obtain ⟨g,r,s,k,j,E,F,G⟩ := bez e.u e.v
    refine ⟨⟨0,g,e.w*j,-e.w*k⟩,⟨0,0,r,s⟩,?_⟩
    ext <;> dsimp [wedge]
    · rw [A,hd]; ring
    · rw [B,hd]; ring
    · rw [C,hd]; ring
    · rw [E]; ring
    · rw [F]; ring
    · linear_combination e.w*G
  have K : x*e.w-y*e.v+z*e.u = 0 := by
    unfold pf at h
    rw [A,B,C] at h
    apply mul_left_cancel₀ hd
    linear_combination h
  refine ⟨⟨d,e.u*m+e.v*n,-e.u*l+e.w*n,-e.v*l-e.w*m⟩,⟨0,x,y,z⟩,?_⟩
  ext <;> dsimp [wedge]
  · rw [A]; ring
  · rw [B]; ring
  · rw [C]; ring
  · linear_combination e.u*U - n*K
  · linear_combination e.v*U + m*K
  · linear_combination e.w*U - l*K

theorem plucker (p q : Q) : pf (wedge p q) = 0 := by dsimp [pf,wedge]; ring
theorem size_diff (d : W) : size (right d) - size (left d) = 12*pf d := by
  dsimp [pf,right,left,size]; ring
theorem right_id (p q : Q) : right (wedge p q) = tail (bar p*q) := by
  ext <;> dsimp [wedge,right,tail,bar] <;> ring
theorem left_id (p q : Q) : left (wedge p q) = tail (q*bar p) := by
  ext <;> dsimp [wedge,left,tail,bar] <;> ring

theorem inject {d e : W} (h : right d = right e) (k : left d = left e) : d=e := by
  have A := congrArg T.t h
  have B := congrArg T.a h
  have C := congrArg T.b h
  have X := congrArg T.t k
  have Y := congrArg T.a k
  have Z := congrArg T.b k
  dsimp [right,left] at A B C X Y Z
  ext <;> omega

theorem compatible (p q : Q) : Compatible (right (wedge p q)) (left (wedge p q)) := by
  constructor
  · have e := size_diff (wedge p q)
    rw [plucker] at e
    omega
  · refine ⟨-((wedge p q).u + (wedge p q).v),?_⟩
    dsimp [right,left]; ring

theorem parity (r : T) : r.t % 2 = 0 ∧ size r % 4 = 0 ∨
    r.t % 2 = 1 ∧ size r % 4 = 3 := by
  generalize h : r.t / 2 = k
  unfold size
  by_cases hr : r.t % 2 = 0
  · left
    refine ⟨hr,?_⟩
    rw [show r.t = 2*k by omega]
    rw [show 3*(2*k)^2 + 4*(r.a^2 + r.a*r.b+r.b^2) =
      4*(3*k^2 + (r.a^2 + r.a*r.b+r.b^2)) by ring]
    omega
  · right
    refine ⟨by omega,?_⟩
    rw [show r.t = 2*k+1 by omega]
    rw [show 3*(2*k+1)^2 + 4*(r.a^2 + r.a*r.b+r.b^2) =
      4*(3*k^2 + 3*k + (r.a^2 + r.a*r.b+r.b^2))+3 by ring]
    omega

theorem pair_exists (r s : T) (h : Compatible r s) :
    ∃ p q : Q, right (wedge p q) = r ∧ left (wedge p q) = s := by
  obtain ⟨hs,⟨j,hj⟩⟩ := h
  let e : W := ⟨(r.t+s.t)/2, j+s.a, j+r.b, j+r.b-s.b, j+s.a-r.a, (r.t-s.t)/2⟩
  have u := parity r
  have v := parity s
  have he : right e = r := by ext <;> dsimp [right,e] <;> omega
  have hf : left e = s := by ext <;> dsimp [left,e] <;> omega
  have f := size_diff e
  rw [he,hf,hs] at f
  obtain ⟨p,q,g⟩ := wedge_exists e (by omega)
  exact ⟨p,q,g.symm ▸ he, g.symm ▸ hf⟩

end HexagonForms
