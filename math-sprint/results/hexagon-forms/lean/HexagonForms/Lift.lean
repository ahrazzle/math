module
public import HexagonForms.Forms
public import Mathlib.FieldTheory.Finite.Basic

/-! Square lifting inside the integral lattice. No class number formula is used. -/
@[expose] public section
namespace HexagonForms
set_option maxHeartbeats 1800000

def Divides (n : ℤ) (r : T) := n ∣ r.t ∧ n ∣ r.a ∧ n ∣ r.b

theorem no_common {r : T} (h : Prim r) {n : ℤ} (d : Divides n r) : n ∣ 1 := by
  obtain ⟨f,hf⟩ := h
  rw [← hf]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right d.1 _) (dvd_mul_of_dvd_right d.2.1 _))
    (dvd_mul_of_dvd_right d.2.2 _)

theorem common_factor {r : T} (h : ¬ Prim r) : ∃ p : ℕ, p.Prime ∧ Divides p r := by
  obtain ⟨d,x,y,z,l,m,n,a,b,c,u⟩ := bez_three r.t r.a r.b
  have nd : d.natAbs ≠ 1 := by
    intro hd
    apply h
    refine ⟨⟨d*l,d*m,d*n⟩,?_⟩
    dsimp [eval]
    rw [a,b,c]
    have v : d=1 ∨ d= -1 := by omega
    rcases v with e|e <;> rw [e] <;> linear_combination u
  obtain ⟨p,hp,he⟩ := Nat.exists_prime_and_dvd nd
  have j : (p : ℤ) ∣ d := Int.natCast_dvd.mpr he
  exact ⟨p,hp,by unfold Divides; rw [a,b,c]; exact ⟨dvd_mul_of_dvd_left j _,
    dvd_mul_of_dvd_left j _,dvd_mul_of_dvd_left j _⟩⟩

theorem act_tail (u z : Q) : tail (u*z*bar u) = turn u (tail z) := by
  ext <;> dsimp [turn,tail,bar] <;> ring

theorem act_mul (u v : Q) (r : T) : turn (u*v) r = turn u (turn v r) := by
  let z : Q := ⟨0,r.t,r.a,r.b⟩
  change tail (u*v*z*bar (u*v)) = _
  rw [barmul,assoc u v z,← assoc _ (bar v),assoc u (v*z) (bar v),act_tail u]
  rfl

theorem act_size (u : Q) (r : T) : size (turn u r) = norm u ^ 2 * size r := by
  let z : Q := ⟨0,r.t,r.a,r.b⟩
  have h : tr (u*z*bar u) = norm u*tr z := by dsimp [tr,bar,norm]; ring
  change size (tail (u*z*bar u)) = norm u ^ 2 * size (tail z)
  rw [hex_norm,hex_norm,h,norm_mul,norm_mul,norm_bar]
  ring

theorem act_divides (u : Q) {r : T} {n : ℤ} (h : Divides n r) : Divides n (turn u r) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := h
  let t := turn u ⟨x,y,z⟩
  have e : turn u r = ⟨n*t.t,n*t.a,n*t.b⟩ := by
    ext <;> dsimp [turn,t,tail,bar] <;> rw [hx,hy,hz] <;> ring
  rw [e]; exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

def trial (x y : ℤ) : Q := ⟨1,0,x,y⟩

open Polynomial FiniteField in
theorem norm_multiple {p : ℕ} (hp : p.Prime) (hn : ¬(p : ℤ) ∣ 3) :
    ∃ x y : ℤ, (p : ℤ) ∣ norm (trial x y) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd with h|h
  · subst p
    exact ⟨1,0,by decide⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).not.mpr hn
    simpa using e
  obtain ⟨a,b,he⟩ := exists_root_sum_quadratic (degree_X_pow_sub_C (by decide : 0 < 2)
    (-1 : ZMod p)) (degree_C_mul_X_pow 2 h3) (by rw [ZMod.card]; exact h)
  simp at he
  refine ⟨(a.val : ℤ)-b.val,2*b.val,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  dsimp [trial,norm]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  linear_combination he

theorem good_trial {p : ℕ} (hp : p.Prime) (hn : ¬ (p : ℤ) ∣ 3)
    {r : T} (pr : Prim r) :
    ∃ q, (p : ℤ) ∣ norm q ∧ q.x=1 ∧ ¬Divides p (turn q r) := by
  obtain ⟨x,y,h⟩ := norm_multiple hp hn
  let u := trial x y
  let v := trial (-x-y) x
  let w := trial y (-x-y)
  have a : norm v = norm u := by dsimp [norm,v,u,trial]; ring
  have b : norm w = norm u := by dsimp [norm,w,u,trial]; ring
  have e1 : (turn u r).a + (turn v r).a + (turn w r).a = 3*r.a := by
    dsimp [turn,bar,tail,u,v,w,trial]; ring
  have e2 : (turn u r).b + (turn v r).b + (turn w r).b = 3*r.b := by
    dsimp [turn,bar,tail,u,v,w,trial]; ring
  by_contra k
  have du : Divides p (turn u r) := by by_contra t; exact k ⟨u,h,rfl,t⟩
  have dv : Divides p (turn v r) := by by_contra t; exact k ⟨v,a.symm ▸ h,rfl,t⟩
  have dw : Divides p (turn w r) := by by_contra t; exact k ⟨w,b.symm ▸ h,rfl,t⟩
  have pp := Nat.prime_iff_prime_int.mp hp
  have ca := dvd_add (dvd_add du.2.1 dv.2.1) dw.2.1
  have cb := dvd_add (dvd_add du.2.2 dv.2.2) dw.2.2
  rw [e1] at ca
  rw [e2] at cb
  have da := (pp.dvd_mul.mp ca).resolve_left hn
  have db := (pp.dvd_mul.mp cb).resolve_left hn
  let A := x^2-y^2+1
  let B := x^2+2*x*y
  let C := 2*x*y+y^2
  let D := -x^2+y^2+1
  have e : 3*r.t = norm u*(3*r.t) -
      ((x-y)*((turn u r).a-(A*r.a+B*r.b)) + (2*x+y)*((turn u r).b-(C*r.a+D*r.b))) := by
    dsimp [turn,bar,tail,u,trial,norm,A,B,C,D]; ring
  have dt : (p : ℤ) ∣ 3*r.t := by
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_add
      (dvd_mul_of_dvd_right (dvd_sub du.2.1 (dvd_add (dvd_mul_of_dvd_right da _)
        (dvd_mul_of_dvd_right db _))) _)
      (dvd_mul_of_dvd_right (dvd_sub du.2.2 (dvd_add (dvd_mul_of_dvd_right da _)
        (dvd_mul_of_dvd_right db _))) _))
  exact hn ((no_common pr (n := p) ⟨(pp.dvd_mul.mp dt).resolve_left hn,da,db⟩).trans
    (one_dvd 3))


theorem get_factor {p : ℕ} (hp : p.Prime) (z : Q) (hz : (p : ℤ) ∣ norm z) (hx : z.x=1) :
    ∃ g a, norm g = (p : ℤ) ∧ z = a*g := by
  have pos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  obtain ⟨g,_,hs,⟨b,hb⟩,⟨a,ha⟩⟩ := gcd_exists (sc p) z (by rw [norm_sc]; exact sq_pos_of_pos pos)
  have dv : (p : ℤ) ∣ norm g := by
    obtain ⟨c,hc⟩ := hz
    have h := normal_divisor (m := bar z) (g := g) (A := p) (C := c)
      (by rw [norm_bar,hc]) (by rw [barb]; exact hs)
    exact h
  have rev : norm g ∣ (p : ℤ) := by
    have e : sc p * bar z = sc (norm g)*(b*bar a) := by
      rw [hb,ha,barmul,← assoc,assoc b,norm_right,cent,assoc]
    have u := congrArg Q.x e
    have v := congrArg Q.y e
    have t : (bar z).x + (bar z).y = 1 := by simp [bar,hx]
    generalize b * bar a = y at u v
    generalize bar z = w at u v t
    simp [sc] at u v
    refine ⟨y.x+y.y,?_⟩
    linear_combination u + v - (p : ℤ)*t
  exact ⟨g,a,Int.dvd_antisymm (norm_nonneg g) pos.le rev dv,ha⟩

theorem lift_prime {p : ℕ} (hp : p.Prime) (hn : ¬(p : ℤ) ∣ 3)
    {r : T} (pr : Prim r) :
    ∃ s, Prim s ∧ size s = (p : ℤ)^2 * size r := by
  obtain ⟨z,hz,hx,nd⟩ := good_trial hp hn pr
  obtain ⟨g,a,hg,e⟩ := get_factor hp z hz hx
  refine ⟨turn g r,?_,by rw [act_size,hg]⟩
  by_contra n
  obtain ⟨q,hq,d⟩ := common_factor n
  have d' := act_divides (bar g) d
  rw [← act_mul,norm_left,hg] at d'
  obtain ⟨f,hf⟩ := pr
  have dd : (q : ℤ) ∣ eval f (turn (sc p) r) :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right d'.1 _) (dvd_mul_of_dvd_right d'.2.1 _))
      (dvd_mul_of_dvd_right d'.2.2 _)
  have eq : eval f (turn (sc p) r) = (p : ℤ)^2*eval f r := by
    dsimp [eval,turn,tail,sc,bar]; ring
  rw [eq,hf,mul_one] at dd
  have dq := Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow dd)
  have eqp : q=p := ((Nat.dvd_prime hp).mp dq).resolve_left hq.ne_one
  subst q
  exact nd (by rw [e,act_mul]; exact act_divides a d)

theorem primitive_seed (r : T) (pos : 0 < size r) (hn : ¬9 ∣ size r) :
    ∃ s, Prim s ∧ size s = size r := by
  suffices h : ∀ k : ℕ, ∀ u : T, 0 < size u → ¬9 ∣ size u → size u=k →
      ∃ s, Prim s ∧ size s = size u from
    h _ r pos hn (Int.natAbs_of_nonneg pos.le).symm
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u hu h9 he
    by_cases h : Prim u
    · exact ⟨u,h,rfl⟩
    obtain ⟨p,hp,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := common_factor h
    let v : T := ⟨x,y,z⟩
    have e : size u = (p:ℤ)^2 * size v := by
      unfold size
      rw [hx,hy,hz]
      dsimp [v]; ring
    have p2 : 2 ≤ (p:ℤ) := by exact_mod_cast hp.two_le
    have ps : 1 < (p:ℤ)^2 := by nlinarith
    have hv : 0 < size v := by
      rw [e] at hu
      exact pos_of_mul_pos_right hu (by omega)
    have lt : (size v).natAbs < k := by
      have := mul_lt_mul_of_pos_right ps hv
      omega
    have np : ¬(p:ℤ) ∣ 3 := by
      intro d
      have d' : p ∣ 3 := by exact_mod_cast d
      have u3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp d').resolve_left hp.ne_one
      subst p
      apply h9
      rw [e]
      exact ⟨size v, by norm_num⟩
    have n9 : ¬9 ∣ size v := fun hh => h9 (by rw [e]; exact dvd_mul_of_dvd_right hh _)
    obtain ⟨s,pr,es⟩ := ih _ lt v hv n9 (Int.natAbs_of_nonneg hv.le).symm
    obtain ⟨w,pw,ew⟩ := lift_prime hp np pr
    exact ⟨w,pw,by rw [ew,es,e]⟩

end HexagonForms
