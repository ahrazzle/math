module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.NormNum
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

-- HexagonForms.Algebra
/-! Two Eisenstein coordinates in the norm-Euclidean quaternion order. -/
namespace HexagonForms

set_option maxHeartbeats 1400000

@[ext] structure Q where
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ
  deriving DecidableEq

@[ext] structure T where
  t : ℤ
  a : ℤ
  b : ℤ
  deriving DecidableEq

def sc (k : ℤ) : Q := ⟨k,0,0,0⟩
def bar (p : Q) : Q := ⟨p.x+p.y, -p.y, -p.u, -p.v⟩
def tail (p : Q) : T := ⟨p.y,p.u,p.v⟩
def tr (p : Q) := 2*p.x+p.y
def size (r : T) := 3*r.t^2 + 4*(r.a^2 + r.a*r.b + r.b^2)
def eval (v r : T) := v.t*r.t + v.a*r.a + v.b*r.b
def Prim (r : T) := ∃ v, eval v r = 1
def Compatible (r s : T) := size r = size s ∧ 3 ∣ r.a-r.b-(s.a-s.b)
def norm (p : Q) := p.x^2+p.x*p.y+p.y^2 + (p.u^2+p.u*p.v+p.v^2)

instance : Add Q := ⟨fun p q => ⟨p.x+q.x,p.y+q.y,p.u+q.u,p.v+q.v⟩⟩
instance : Sub Q := ⟨fun p q => ⟨p.x-q.x,p.y-q.y,p.u-q.u,p.v-q.v⟩⟩
instance : Mul Q := ⟨fun p q =>
  ⟨p.x*q.x - p.y*q.y - (p.u+p.v)*q.u - p.v*q.v,
   p.x*q.y + p.y*q.x + p.y*q.y - p.u*q.v + p.v*q.u,
   (p.x+p.y)*q.u + p.y*q.v + p.u*q.x - p.v*q.y,
   p.x*q.v - p.y*q.u + p.u*q.y + p.v*q.x + p.v*q.y⟩⟩

@[simp] theorem add_x (p q : Q) : (p+q).x = p.x+q.x := rfl
@[simp] theorem sub_x (p q : Q) : (p-q).x = p.x-q.x := rfl
@[simp] theorem mul_x (p q : Q) : (p*q).x = p.x*q.x - p.y*q.y - (p.u+p.v)*q.u - p.v*q.v := rfl
@[simp] theorem add_y (p q : Q) : (p+q).y = p.y+q.y := rfl
@[simp] theorem sub_y (p q : Q) : (p-q).y = p.y-q.y := rfl
@[simp] theorem mul_y (p q : Q) : (p*q).y = p.x*q.y + p.y*q.x + p.y*q.y - p.u*q.v + p.v*q.u := rfl
@[simp] theorem add_u (p q : Q) : (p+q).u = p.u+q.u := rfl
@[simp] theorem sub_u (p q : Q) : (p-q).u = p.u-q.u := rfl
@[simp] theorem mul_u (p q : Q) : (p*q).u = (p.x+p.y)*q.u + p.y*q.v + p.u*q.x - p.v*q.y := rfl
@[simp] theorem add_v (p q : Q) : (p+q).v = p.v+q.v := rfl
@[simp] theorem sub_v (p q : Q) : (p-q).v = p.v-q.v := rfl
@[simp] theorem mul_v (p q : Q) : (p*q).v = p.x*q.v - p.y*q.u + p.u*q.y + p.v*q.x + p.v*q.y := rfl

def lin (p q : Q) (a b : ℤ) := sc a * p + sc b * q

theorem assoc (p q r : Q) : p*q*r = p*(q*r) := by ext <;> dsimp <;> ring
theorem qadd (p q r : Q) : (p+q)*r = p*r + q*r := by ext <;> dsimp <;> ring
theorem subleft (p q r : Q) : p*(q-r) = p*q - p*r := by ext <;> dsimp <;> ring
theorem qsub (p q r : Q) : (p-q)*r = p*r - q*r := by ext <;> dsimp <;> ring
theorem dist (p q r : Q) : p*(q+r) = p*q + p*r := by ext <;> dsimp <;> ring
theorem cent (n : ℤ) (p : Q) : p*sc n = sc n*p := by ext <;> dsimp [sc] <;> ring
theorem scalar_mul (n m : ℤ) : sc n * sc m = sc (n*m) := by ext <;> dsimp [sc] <;> ring
theorem barmul (p q : Q) : bar (p*q) = bar q * bar p := by ext <;> dsimp [bar] <;> ring
@[simp] theorem barb (p : Q) : bar (bar p) = p := by ext <;> dsimp [bar] <;> ring
theorem norm_left (p : Q) : bar p*p = sc (norm p) := by ext <;> dsimp [bar,sc,norm] <;> ring
theorem norm_right (p : Q) : p*bar p = sc (norm p) := by ext <;> dsimp [bar,sc,norm] <;> ring
theorem norm_mul (p q : Q) : norm (p*q) = norm p * norm q := by
  have h := norm_left (p*q)
  rw [barmul, ← assoc, assoc (bar q), norm_left, cent, assoc, norm_left, scalar_mul] at h
  exact (congrArg Q.x h).symm
theorem norm_sc (n : ℤ) : norm (sc n) = n^2 := by simp [norm,sc]
theorem norm_bar (p : Q) : norm (bar p) = norm p := by dsimp [norm,bar]; ring
theorem pos_id (p : Q) : 4*norm p =
    (2*p.x+p.y)^2 + 3*p.y^2 + (2*p.u+p.v)^2 + 3*p.v^2 := by unfold norm; ring
theorem norm_nonneg (p : Q) : 0 ≤ norm p := by
  nlinarith only [pos_id p, sq_nonneg (2*p.x+p.y),sq_nonneg p.y,
    sq_nonneg (2*p.u+p.v),sq_nonneg p.v]
theorem norm_zero {p : Q} (h : norm p = 0) : p = sc 0 := by
  have z := pos_id p
  rw [h] at z
  have a := sq_nonneg (2*p.x+p.y)
  have b := sq_nonneg p.y
  have c := sq_nonneg (2*p.u+p.v)
  have d := sq_nonneg p.v
  have v : p.v = 0 := by nlinarith
  have y : p.y = 0 := by nlinarith
  rw [v,y] at z
  ext <;> dsimp [sc] <;> nlinarith

theorem norm_add (p q : Q) : norm (p+q) = norm p + tr (bar p*q) + norm q := by
  dsimp [norm,tr,bar]; ring
theorem hex_norm (m : Q) : size (tail m) = 4*norm m - (tr m)^2 := by
  dsimp [size,tail,norm,tr]; ring

theorem scale_eval (v : T) (n : ℤ) (p : Q) :
    eval v (tail (sc n * p)) = n * eval v (tail p) := by
  dsimp [eval,tail,sc]; ring

theorem lin_scale (p q : Q) (a b : ℤ) : lin p q a b =
  ⟨a*p.x+b*q.x, a*p.y+b*q.y, a*p.u+b*q.u, a*p.v+b*q.v⟩ := by
  ext <;> dsimp [lin,sc] <;> ring
theorem change_unit (g p q : Q) (a b : ℤ) :
    lin (g*p) (g*q) a b = g*lin p q a b := by
  unfold lin
  rw [dist, ← assoc, ← assoc g, ← assoc, ← assoc g, cent, cent b, assoc, assoc]

end HexagonForms

-- HexagonForms.Division
/-! Right gcd by minimizing the norm of a left linear combination. -/
namespace HexagonForms

set_option maxHeartbeats 1400000

theorem round_one (x : ℤ) {d : ℤ} (hd : 0 < d) :
    ∃ k : ℤ, -d ≤ x - 2*d*k ∧ x - 2*d*k ≤ d := by
  refine ⟨(x+d)/(2*d),?_⟩
  have he := Int.emod_add_mul_ediv (x+d) (2*d)
  have hp : 0 < 2*d := by omega
  have hlo := Int.emod_nonneg (x+d) hp.ne'
  have hhi := Int.emod_lt_of_pos (x+d) hp
  omega

theorem round_pair (x y : ℤ) {d : ℤ} (hd : 0 < d) :
    ∃ a b : ℤ, 16*((x-d*a)^2+(x-d*a)*(y-d*b)+(y-d*b)^2) ≤ 7*d^2 := by
  obtain ⟨b,hb,hb'⟩ := round_one (2*y) hd
  obtain ⟨a,ha,ha'⟩ := round_one (2*x+y-d*b) hd
  have h : ∀ z : ℤ, -d ≤ z → z ≤ d → z^2 ≤ d^2 := by
    intro z hl hr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ d+z by omega)]
  exact ⟨a,b,by nlinarith only [h _ hb hb', h _ ha ha']⟩

theorem approx (p : Q) {d : ℤ} (hd : 0 < d) :
    ∃ a : Q, norm (p - sc d * a) < d^2 := by
  obtain ⟨x,y,h⟩ := round_pair p.x p.y hd
  obtain ⟨u,v,k⟩ := round_pair p.u p.v hd
  refine ⟨⟨x,y,u,v⟩, ?_⟩
  simp [norm,sc]
  nlinarith only [h,k,sq_pos_of_pos hd]

theorem division (p q : Q) (h : 0 < norm q) :
    ∃ a : Q, norm (p-a*q) < norm q := by
  obtain ⟨a,ha⟩ := approx (p*bar q) h
  have e : (p-a*q)*bar q = p*bar q - sc (norm q)*a := by
    rw [qsub,assoc,norm_right,cent]
  rw [← e,norm_mul,norm_bar,pow_two] at ha
  exact ⟨a,lt_of_mul_lt_mul_right ha h.le⟩

def Span (p q x : Q) := ∃ a b : Q, x = a*p + b*q

theorem in_left (p q : Q) : Span p q p := by
  exact ⟨sc 1, sc 0, by ext <;> simp [sc]⟩

theorem in_right (p q : Q) : Span p q q := by
  exact ⟨sc 0, sc 1, by ext <;> simp [sc]⟩

theorem sub_span {p q x y : Q} (a : Q) (hx : Span p q x) (hy : Span p q y) :
    Span p q (x - a*y) := by
  obtain ⟨b,c,rfl⟩ := hx
  obtain ⟨d,e,rfl⟩ := hy
  refine ⟨b-a*d,c-a*e,?_⟩
  rw [dist, qsub, qsub, assoc, assoc]
  generalize b*p = u; generalize c*q = v
  generalize a*(d*p) = w; generalize a*(e*q) = t
  ext <;> simp only [add_x,add_y,add_u,add_v,sub_x,sub_y,sub_u,sub_v] <;> ring

theorem gcd_exists (p q : Q) (hp : 0 < norm p) :
    ∃ g : Q, 0 < norm g ∧ Span p q g ∧ (∃ a, p = a*g) ∧ (∃ b, q = b*g) := by
  classical
  let P (n : ℕ) := ∃ x, Span p q x ∧ 0 < norm x ∧ norm x = n
  have nonempty : ∃ n, P n := ⟨(norm p).natAbs,p,in_left p q,hp,
    (Int.natAbs_of_nonneg hp.le).symm⟩
  obtain ⟨g,hg,hpos,he⟩ := Nat.find_spec nonempty
  have divides : ∀ x, Span p q x → ∃ b, x = b*g := by
    intro x hx
    obtain ⟨b,hb⟩ := division x g hpos
    have hz : norm (x-b*g) = 0 := by
      by_contra h
      have h1 := norm_nonneg (x-b*g)
      have h2 : P (norm (x-b*g)).natAbs :=
        ⟨_, sub_span b hx hg, by omega, (Int.natAbs_of_nonneg h1).symm⟩
      have h3 := Nat.find_min' nonempty h2
      omega
    have hq := norm_zero hz
    exact ⟨b, Q.ext (by have := congrArg Q.x hq; simp only [sc,sub_x] at this; omega)
      (by have := congrArg Q.y hq; simp only [sc,sub_y] at this; omega)
      (by have := congrArg Q.u hq; simp only [sc,sub_u] at this; omega)
      (by have := congrArg Q.v hq; simp only [sc,sub_v] at this; omega)⟩
  exact ⟨g,hpos,hg,divides p (in_left p q),divides q (in_right p q)⟩

end HexagonForms

-- HexagonForms.Frames
/-! Existence and uniqueness up to one common left unit for the frame
with prescribed first norm and prescribed right product. -/
namespace HexagonForms

set_option maxHeartbeats 1200000

theorem normal_divisor {A C : ℤ} {m g : Q} (hm : norm m = A*C)
    (h : Span (sc A) (bar m) g) : A ∣ norm g := by
  obtain ⟨a,b,rfl⟩ := h
  rw [cent, norm_add, norm_mul, norm_sc, norm_mul, norm_bar, hm, barmul]
  have hb : bar (sc A) = sc A := by ext <;> simp [bar,sc]
  rw [hb,cent,assoc]
  generalize bar a * (b*bar m) = y
  have ht : tr (sc A * y) = A * tr y := by dsimp [tr,sc]; ring
  rw [ht]
  exact ⟨A*norm a + tr y + norm b*C, by ring⟩

theorem reverse_divisor {A : ℤ} {m g a r : Q} (prim : Prim (tail m))
    (ha : sc A = a*g) (hr : m = bar g*r) : norm g ∣ A := by
  obtain ⟨v,hv⟩ := prim
  have h : sc A * m = sc (norm g) * (a*r) := by
    rw [ha,hr,← assoc,assoc a,norm_right,cent,assoc]
  have he := congrArg (fun q => eval v (tail q)) h
  simp only [scale_eval,hv,mul_one] at he
  exact ⟨_,he⟩

theorem make_frame {A C : ℤ} {m : Q}
    (ha : 0 < A) (hm : norm m = A*C) (prim : Prim (tail m)) :
    ∃ p q : Q, norm p = A ∧ norm q = C ∧ bar p*q = m ∧ Span (sc A) (bar m) p := by
  have hp : 0 < norm (sc A) := by rw [norm_sc]; exact sq_pos_of_pos ha
  obtain ⟨g,hg,h,a,⟨b,hb⟩⟩ := gcd_exists _ (bar m) hp
  obtain ⟨u,hu⟩ := a
  have hr : m = bar g * bar b := by rw [← barmul, ← hb,barb]
  have eq := Int.dvd_antisymm ha.le hg.le (normal_divisor hm h) (reverse_divisor prim hu hr)
  have hc := hm
  rw [hr, norm_mul, norm_bar g, ← eq] at hc
  exact ⟨g,bar b,eq.symm,mul_left_cancel₀ ha.ne' hc,hr.symm,h⟩

theorem left_unit (u p q : Q) (hu : norm u = 1) :
    bar (u*p)*(u*q) = bar p*q := by
  rw [barmul, ← assoc,assoc (bar p),norm_left,hu]
  have h : bar p * sc 1 = bar p := by ext <;> simp [sc]
  rw [h]

theorem of_span {m g h p q : Q}
    (hg : 0 < norm g) (hs : Span (sc (norm g)) (bar m) g)
    (hh : bar g*h = m) (hp : norm p = norm g) (hq : bar p*q = m) :
    ∃ u : Q, norm u = 1 ∧ g = u*p ∧ h = u*q := by
  obtain ⟨a,b,he⟩ := hs
  let u := a*bar p + b*bar q
  have eg : g = u*p := by
    unfold u
    rw [qadd,assoc,assoc b,norm_left,hp,← qbar]
    exact he
  have hu : norm u = 1 := by
    apply mul_right_cancel₀ hg.ne'
    simpa only [norm_mul,hp,one_mul] using (congrArg norm eg).symm
  refine ⟨u,hu,eg,?_⟩
  have heq : bar g*h = bar g*(u*q) := by
    rw [hh,eg,left_unit _ _ _ hu,hq]
  have f := congrArg (fun x => g*x) heq
  simp only [← assoc g (bar g),norm_right] at f
  generalize u*q = z at f ⊢
  ext
  all_goals
    apply mul_left_cancel₀ hg.ne'
  · simpa [sc] using congrArg Q.x f
  · simpa [sc] using congrArg Q.y f
  · simpa [sc] using congrArg Q.u f
  · simpa [sc] using congrArg Q.v f
where
  qbar : bar m = bar q * p := by rw [← hq,barmul,barb]

theorem frame_unique {p q r s : Q} (hp : 0 < norm p) (pr : Prim (tail (bar p*q)))
    (h : norm p = norm r) (e : bar p*q = bar r*s) :
    ∃ u : Q, norm u = 1 ∧ r = u*p ∧ s = u*q := by
  have nm : norm (bar p*q) = norm p * norm q := by rw [norm_mul,norm_bar]
  obtain ⟨g,k,hg,_,hk,hs⟩ := make_frame hp nm pr
  have hgp : 0 < norm g := hg.symm ▸ hp
  rw [← hg] at hs
  obtain ⟨u,hu,up,uq⟩ := of_span hgp hs hk hg.symm rfl
  obtain ⟨v,hv,vr,vs⟩ := of_span hgp hs hk (h.symm.trans hg.symm) e.symm
  have inv (x : Q) : bar v * (v*x) = x := by
    rw [← assoc, norm_left, hv]
    ext <;> simp [sc]
  exact ⟨bar v*u, by rw [norm_mul,norm_bar,hv,hu,mul_one],
    by rw [assoc,← up,vr,inv], by rw [assoc,← uq,vs,inv]⟩

end HexagonForms

-- HexagonForms.Wedge
/-! Integral inversion of a decomposable system of six minors. -/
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

-- HexagonForms.Plane
/-! A Bezout functional on the first triple recovers an integral basis. -/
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

-- HexagonForms.Forms
/-! The two actions on frames, using proper changes of variables. -/
namespace HexagonForms

set_option maxHeartbeats 2000000

@[ext] structure Form where
  A : ℤ
  B : ℤ
  C : ℤ
  deriving DecidableEq

def disc (f : Form) := 4*f.A*f.C - f.B^2
def valid (D : ℤ) (f : Form) := 0 < f.A ∧ disc f = D
def shape (p q : Q) : Form := ⟨norm p,tr (bar p*q),norm q⟩
def quad (f : Form) (a b : ℤ) := f.A*a^2 + f.B*a*b + f.C*b^2
def change (f : Form) (a b c d : ℤ) : Form :=
  ⟨quad f a b, 2*f.A*a*c + f.B*(a*d+b*c) + 2*f.C*b*d, quad f c d⟩
def Proper (f g : Form) := ∃ a b c d, a*d-b*c=1 ∧ change f a b c d = g

def turn (u : Q) (s : T) : T := tail (u * ⟨0,s.t,s.a,s.b⟩ * bar u)
def Orbit (s t : T) := ∃ u, norm u = 1 ∧ turn u s = t

theorem disc_shape (p q : Q) :
    disc (shape p q) = size (right (wedge p q)) := by
  rw [right_id,hex_norm,norm_mul,norm_bar]
  dsimp [shape,disc]
  ring

theorem valid_shape {p q : Q} (h : 0 < size (right (wedge p q))) :
    valid (size (right (wedge p q))) (shape p q) := by
  refine ⟨?_,disc_shape p q⟩
  change 0 < norm p
  by_contra e
  have hp : norm p = 0 := by have := norm_nonneg p; omega
  rw [← disc_shape] at h
  unfold disc shape at h
  dsimp at h
  rw [hp] at h
  nlinarith [sq_nonneg (tr (bar p*q))]

theorem form_exists (r : T) (prim : Prim r) (f : Form) (h : valid (size r) f) :
    ∃ p q, right (wedge p q) = r ∧ shape p q = f := by
  obtain ⟨ha,hd⟩ := h
  have hp := parity r
  have hb : f.B % 2 = r.t % 2 := by
    have aux : f.B%2=0 ∧ disc f%4=0 ∨ f.B%2=1 ∧ disc f%4=3 := by
      let k := f.B/2
      unfold disc
      by_cases hz : f.B%2=0
      · left
        refine ⟨hz,?_⟩
        rw [show f.B = 2*k by unfold k; omega, show 4*f.A*f.C-(2*k)^2 =
          4*(f.A*f.C-k^2) by ring]
        omega
      · right
        refine ⟨by omega,?_⟩
        rw [show f.B = 2*k+1 by unfold k; omega, show 4*f.A*f.C-(2*k+1)^2 =
          4*(f.A*f.C-k^2-k)-1 by ring]
        omega
    omega
  let m : Q := ⟨(f.B-r.t)/2,r.t,r.a,r.b⟩
  have ht : tr m = f.B := by dsimp [tr,m]; omega
  have he : tail m = r := rfl
  have hn : norm m = f.A*f.C := by
    have e := hex_norm m
    rw [he,ht,← hd] at e
    unfold disc at e
    linarith
  obtain ⟨p,q,a,c,e,_⟩ := make_frame ha hn (he.symm ▸ prim)
  refine ⟨p,q,by rw [right_id,e,he],?_⟩
  unfold shape
  rw [a,c,e,ht]

theorem gram (p q : Q) (a b c d : ℤ) :
    shape (lin p q a b) (lin p q c d) = change (shape p q) a b c d := by
  rw [lin_scale,lin_scale]
  ext <;> dsimp [shape,change,quad,tr,norm,bar] <;> ring

theorem unit_shape (p q u : Q) (hu : norm u = 1) :
    shape (u*p) (u*q) = shape p q := by
  unfold shape
  rw [left_unit _ _ _ hu,norm_mul,norm_mul,hu,one_mul,one_mul]

theorem turn_left (p q u : Q) :
    left (wedge (u*p) (u*q)) = turn u (left (wedge p q)) := by
  have act (x : Q) : tail (u*x*bar u) = turn u (tail x) := by
    ext <;> dsimp [turn,tail,bar] <;> ring
  rw [left_id,left_id,barmul,← assoc,assoc u q,act]

theorem right_fixed (p q u : Q) (hu : norm u = 1) :
    right (wedge (u*p) (u*q)) = right (wedge p q) := by
  rw [right_id,right_id,left_unit _ _ _ hu]

theorem match_frames {p q x y : Q} (prim : Prim (right (wedge p q)))
    (pos : 0 < size (right (wedge p q))) (same : right (wedge p q) = right (wedge x y))
    (form : shape p q = shape x y) :
    ∃ u, norm u = 1 ∧ x=u*p ∧ y=u*q := by
  rw [right_id,right_id] at same
  have ht : tr (bar p*q) = tr (bar x*y) := congrArg Form.B form
  have eq : bar p*q = bar x*y := by
    generalize bar p*q = z at same ht ⊢
    generalize bar x*y = w at same ht ⊢
    have a := congrArg T.t same
    have b := congrArg T.a same
    have c := congrArg T.b same
    dsimp [tail] at a b c
    unfold tr at ht
    ext <;> omega
  exact frame_unique (valid_shape pos).1 (by rwa [← right_id]) (congrArg Form.A form) eq

theorem same_orbit_iff {p q x y : Q} (prim : Prim (right (wedge p q)))
    (pos : 0 < size (right (wedge p q))) (same : right (wedge p q) = right (wedge x y)) :
    Orbit (left (wedge p q)) (left (wedge x y)) ↔ Proper (shape p q) (shape x y) := by
  constructor
  · rintro ⟨u,hu,h⟩
    rw [← turn_left] at h
    have e := inject ((right_fixed p q u hu).trans same) h
    obtain ⟨a,b,c,d,hd,hx,hy⟩ := coordinates (by rwa [right_fixed p q u hu]) e
    exact ⟨a,b,c,d,hd,by rw [← unit_shape p q u hu, ← gram,hx,hy]⟩
  · rintro ⟨a,b,c,d,hd,h⟩
    rw [← gram] at h
    have e := change_one p q hd
    obtain ⟨u,hu,hx,hy⟩ := match_frames (by rwa [e]) (by rwa [e]) (by rwa [e]) h
    exact ⟨u,hu,by rw [hx,hy,turn_left,e]⟩

end HexagonForms

-- HexagonForms.Lift
/-! Square lifting inside the integral lattice. No class number formula is used. -/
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

-- HexagonForms.Content
/-! The content of a form is read directly from its target triple. -/
namespace HexagonForms
set_option maxHeartbeats 1500000

theorem frame_bezout (p q : Q) (pr : Prim (tail (bar p*q))) :
    ∃ a b : Q, p*a + q*b = sc 1 := by
  have hp : 0 < norm (bar p) := by
    rw [norm_bar]
    by_contra e
    have h := norm_zero (show norm p=0 by have := norm_nonneg p; omega)
    obtain ⟨f,hf⟩ := pr
    rw [h] at hf
    simp [eval,tail,sc,bar] at hf
  obtain ⟨g,hg,⟨x,y,hs⟩,⟨a,ha⟩,⟨b,hb⟩⟩ := gcd_exists (bar p) (bar q) hp
  have h1 : bar p*q = sc (norm g)*(a*bar b) := by
    have hq : q = bar g*bar b := by rw [← barmul,← hb,barb]
    rw [ha,hq,← assoc,assoc a,norm_right,cent,assoc]
  obtain ⟨f,hf⟩ := pr
  rw [h1,scale_eval] at hf
  have dvd : norm g ∣ 1 := ⟨_,hf.symm⟩
  have one : norm g=1 := by have := Int.le_of_dvd (by decide : (0:ℤ)<1) dvd; omega
  have ba (u v : Q) : bar (u+v) = bar u + bar v := by ext <;> dsimp [bar] <;> ring
  have eh : bar g = p*bar x + q*bar y := by
    exact (congrArg bar hs).trans (by rw [ba,barmul,barmul,barb,barb])
  refine ⟨bar x*g,bar y*g,?_⟩
  rw [← assoc,← assoc q,← qadd,← eh,norm_left,one]

theorem action_first (p q : Q) : q*bar p*p = sc (norm p)*q := by
  rw [assoc,norm_left,cent]

theorem action_second (p q : Q) :
    q*bar p*q = sc (tr (bar p*q))*q - sc (norm q)*p := by
  have e : bar p*q = sc (tr (bar p*q)) - bar q*p := by
    ext <;> dsimp [bar,tr,sc] <;> ring
  calc
    _ = q*(bar p*q) := assoc _ _ _
    _ = q*(sc (tr (bar p*q)) - bar q*p) := congrArg (q*·) e
    _ = _ := by rw [subleft,cent,← assoc,norm_right]

theorem content_to_target (p q : Q) (pr : Prim (right (wedge p q))) (n : ℤ)
    (ha : n ∣ norm p) (hb : n ∣ tr (bar p*q)) (hc : n ∣ norm q) :
    Divides n (left (wedge p q)) := by
  rw [right_id] at pr
  obtain ⟨u,v,e⟩ := frame_bezout p q pr
  obtain ⟨a,h1⟩ := ha
  obtain ⟨b,h2⟩ := hb
  obtain ⟨c,h3⟩ := hc
  have eq : q*bar p = sc n*(sc a*q*u + (sc b*q-sc c*p)*v) := by
    have h : q*bar p = q*bar p*sc 1 := by
      generalize q*bar p = z
      ext <;> simp [sc]
    calc
      _ = q*bar p*sc 1 := h
      _ = _ := by
        rw [← e,dist,← assoc _ p,← assoc _ q v, action_first,action_second,h1,h2,h3,
          ← scalar_mul,← scalar_mul,← scalar_mul]
        rw [dist (sc n),← assoc (sc n) _ u,← assoc (sc n) _ v,subleft,
          ← assoc (sc n) (sc a),← assoc (sc n) (sc b),← assoc (sc n) (sc c)]
  rw [left_id,eq]
  generalize sc a * q * u + (sc b * q - sc c * p) * v = z
  exact ⟨⟨z.y,by simp [tail,sc]⟩,⟨z.u,by simp [tail,sc]⟩,⟨z.v,by simp [tail,sc]⟩⟩

theorem coeff_div {p q z : Q} {a b n : ℤ} (pr : Prim (right (wedge p q)))
    (h : lin p q a b = sc n*z) : n ∣ a ∧ n ∣ b := by
  obtain ⟨f,hf⟩ := pr
  change coeff f p q = 1 at hf
  have e : coeff f (lin p q a b) q = a*coeff f p q := by
    rw [lin_scale]; dsimp [coeff,wedge,right,eval]; ring
  have j : coeff f p (lin p q a b) = b*coeff f p q := by
    rw [lin_scale]; dsimp [coeff,wedge,right,eval]; ring
  rw [h,hf,mul_one] at e j
  refine ⟨⟨coeff f z q,?_⟩,⟨coeff f p z,?_⟩⟩
  · rw [← e]; dsimp [coeff,wedge,right,eval,sc]; ring
  · rw [← j]; dsimp [coeff,wedge,right,eval,sc]; ring

theorem content (p q : Q) (pr : Prim (right (wedge p q))) (n : ℤ) :
    Divides n (left (wedge p q)) ↔ n ∣ norm p ∧ n ∣ tr (bar p*q) ∧ n ∣ norm q := by
  refine ⟨?_,fun h => content_to_target p q pr n h.1 h.2.1 h.2.2⟩
  rw [left_id]
  intro h
  have split (x : Q) (k : Divides n (tail x)) : ∃ e z, x = sc e + sc n*z := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := k
    refine ⟨x.x,⟨0,a,b,c⟩,?_⟩
    dsimp [tail] at ha hb hc
    ext <;> simp [sc,ha,hb,hc]
  obtain ⟨e,z,he⟩ := split _ h
  have first : lin p q (-e) (norm p) = sc n*(z*p) := by
    have h1 := action_first p q
    rw [he,qadd,assoc (sc n)] at h1
    unfold lin
    rw [← h1]
    generalize sc n*(z*p) = x
    ext <;> dsimp [sc] <;> ring
  have second : lin p q (-norm q) (tr (bar p*q)-e) = sc n*(z*q) := by
    have h2 := action_second p q
    rw [he,qadd,assoc (sc n)] at h2
    have j (u v w t : Q) (a : u + v = w-t) : v = w-t-u := by
      rw [← a]
      ext <;> dsimp <;> ring
    rw [j _ _ _ _ h2]
    unfold lin
    generalize tr (bar p*q) = b
    generalize norm q = c
    ext <;> dsimp [sc] <;> ring
  obtain ⟨a,b⟩ := coeff_div pr first
  obtain ⟨c,d⟩ := coeff_div pr second
  exact ⟨b,by simpa using dvd_sub d a,by simpa using c⟩

end HexagonForms

-- HexagonForms.Count
/-! Count the two fibers over a fixed form, including its proper automorphisms. -/
namespace HexagonForms

set_option maxHeartbeats 3000000

abbrev Units := {u : Q // norm u = 1}
abbrev Frames (r : T) (f : Form) :=
  {b : Q × Q // right (wedge b.1 b.2) = r ∧ shape b.1 b.2 = f}
def other {r : T} {f : Form} (b : Frames r f) := left (wedge b.val.1 b.val.2)
abbrev Targets (r : T) (f : Form) := {s : T // ∃ b : Frames r f, other b = s}

@[ext] structure Matrix where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

abbrev Aut (f : Form) :=
  {m : Matrix // m.a*m.d-m.b*m.c=1 ∧ change f m.a m.b m.c m.d = f}

private def us : Finset Q :=
  {⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨-1,1,0,0⟩,⟨-1,0,0,0⟩,⟨0,-1,0,0⟩,⟨1,-1,0,0⟩,
   ⟨0,0,1,0⟩,⟨0,0,0,1⟩,⟨0,0,-1,1⟩,⟨0,0,-1,0⟩,⟨0,0,0,-1⟩,⟨0,0,1,-1⟩}

private theorem bounded (x : ℤ) (h : 3*x^2 ≤ 4) : -1 ≤ x ∧ x ≤ 1 := by
  constructor <;> by_contra e
  · have : x ≤ -2 := by omega
    nlinarith
  · have : 2 ≤ x := by omega
    nlinarith

private theorem members (p : Q) : norm p = 1 ↔ p ∈ us := by
  constructor
  · intro h
    have eq := pos_id p
    rw [h] at eq
    have hx := bounded p.x (by nlinarith only [eq,sq_nonneg (2*p.y+p.x), sq_nonneg (2*p.u+p.v),sq_nonneg p.v])
    have hy := bounded p.y (by nlinarith only [eq,sq_nonneg (2*p.x+p.y), sq_nonneg (2*p.u+p.v),sq_nonneg p.v])
    have hu := bounded p.u (by nlinarith only [eq,sq_nonneg (2*p.v+p.u), sq_nonneg (2*p.x+p.y),sq_nonneg p.y])
    have hv := bounded p.v (by nlinarith only [eq,sq_nonneg (2*p.u+p.v), sq_nonneg (2*p.x+p.y),sq_nonneg p.y])
    obtain ⟨x,y,u,v⟩ := p
    dsimp at hx hy hu hv
    obtain ⟨_,_⟩ := hx
    obtain ⟨_,_⟩ := hy
    obtain ⟨_,_⟩ := hu
    obtain ⟨_,_⟩ := hv
    interval_cases x <;> interval_cases y <;> interval_cases u <;> interval_cases v <;>
      first | decide | exfalso; revert h; decide
  · intro e
    simp only [us, Finset.mem_insert, Finset.mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem units_card : Nat.card Units = 12 := by
  have he : Units = ↥us := by
    change {q : Q // norm q = 1} = {q : Q // q ∈ us}
    simp_rw [members]
  rw [he,Nat.card_eq_fintype_card,Fintype.card_coe]
  decide

private theorem cancel {p u v : Q} (hp : 0 < norm p) (e : u*p=v*p) : u=v := by
  have h := congrArg (fun x => x * bar p) e
  simp only [assoc,norm_right,cent] at h
  ext <;> apply mul_left_cancel₀ hp.ne'
  · simpa [sc] using congrArg Q.x h
  · simpa [sc] using congrArg Q.y h
  · simpa [sc] using congrArg Q.u h
  · simpa [sc] using congrArg Q.v h

theorem frame_card {r : T} (pr : Prim r) (pos : 0 < size r) {f : Form}
    (hf : valid (size r) f) : Nat.card (Frames r f) = 12 := by
  obtain ⟨p,q,h1,h2⟩ := form_exists r pr f hf
  let F : Units → Frames r f := fun u =>
    ⟨(u.val*p,u.val*q), (right_fixed p q u.val u.property).trans h1,
      (unit_shape p q u.val u.property).trans h2⟩
  have hb : Function.Bijective F := by
    constructor
    · intro u v e
      have h : u.val*p = v.val*p := congrArg (fun b : Frames r f => b.val.1) e
      exact Subtype.ext (cancel (valid_shape (by rwa [h1] : 0 < size (right (wedge p q)))).1 h)
    · rintro ⟨⟨x,y⟩,hx,hy⟩
      obtain ⟨u,hu,he,he'⟩ := match_frames (by rwa [h1]) (by rwa [h1])
        (h1.trans hx.symm) (h2.trans hy.symm)
      exact ⟨⟨u,hu⟩,Subtype.ext (Prod.ext he.symm he'.symm)⟩
  rw [← Nat.card_eq_of_bijective F hb,units_card]

private theorem linear_unique {p q : Q} (pr : Prim (right (wedge p q)))
    {a b c d : ℤ} (h : lin p q a b = lin p q c d) : a=c ∧ b=d := by
  obtain ⟨f,hf⟩ := pr
  have le (i j : ℤ) : coeff f (lin p q i j) q = i*coeff f p q := by
    rw [lin_scale]; dsimp [coeff,eval,right,wedge]; ring
  have ri (i j : ℤ) : coeff f p (lin p q i j) = j*coeff f p q := by
    rw [lin_scale]; dsimp [coeff,eval,right,wedge]; ring
  change coeff f p q = 1 at hf
  have h₁ := le a b
  have h₂ := ri a b
  rw [h,le,hf,mul_one,mul_one] at h₁
  rw [h,ri,hf,mul_one,mul_one] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

def proj {r : T} {f : Form} (b : Frames r f) : Targets r f := ⟨other b,b,rfl⟩

private def rebase {r : T} {f : Form} (b : Frames r f) (m : Aut f) : Frames r f :=
  ⟨(lin b.val.1 b.val.2 m.val.a m.val.b,lin b.val.1 b.val.2 m.val.c m.val.d),
    by dsimp; rw [change_one _ _ m.property.1, b.property.1],
    by dsimp; rw [gram,b.property.2,m.property.2]⟩

theorem fiber_card {r : T} {f : Form} (pr : Prim r) (s : Targets r f) :
    Nat.card {b : Frames r f // proj b = s} = Nat.card (Aut f) := by
  obtain ⟨b,hb⟩ := s.property
  let F : Aut f → {x : Frames r f // proj x = s} := fun m =>
    ⟨rebase b m, Subtype.ext (by
      change left (wedge (lin _ _ _ _) (lin _ _ _ _)) = _
      rw [change_one _ _ m.property.1]; exact hb)⟩
  have hpr : Prim (right (wedge b.val.1 b.val.2)) := by rw [b.property.1]; exact pr
  have bij : Function.Bijective F := by
    constructor
    · intro i j e
      have h : rebase b i = rebase b j := congrArg Subtype.val e
      have u := linear_unique hpr (a := i.val.a) (b := i.val.b) (c := j.val.a) (d := j.val.b)
        (congrArg (fun w : Frames r f => w.val.1) h)
      have v := linear_unique hpr (a := i.val.c) (b := i.val.d) (c := j.val.c) (d := j.val.d)
        (congrArg (fun w : Frames r f => w.val.2) h)
      exact Subtype.ext (Matrix.ext u.1 u.2 v.1 v.2)
    · rintro ⟨x,hx⟩
      have e : other b = other x := hb.trans (congrArg Subtype.val hx).symm
      have he := inject (b.property.1.trans x.property.1.symm) e
      obtain ⟨a,k,c,d,hd,h1,h2⟩ := coordinates hpr he
      have eq := gram b.val.1 b.val.2 a k c d
      rw [h1,h2,x.property.2,b.property.2] at eq
      exact ⟨⟨⟨a,k,c,d⟩,hd,eq.symm⟩,Subtype.ext (Subtype.ext (Prod.ext h1 h2))⟩
  exact (Nat.card_eq_of_bijective F bij).symm

theorem mass {r : T} (pr : Prim r) (pos : 0 < size r) {f : Form}
    (hf : valid (size r) f) : Nat.card (Targets r f) * Nat.card (Aut f) = 12 := by
  classical
  have hc := frame_card pr pos hf
  have : Finite (Frames r f) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (Targets r f) := Finite.of_surjective proj (by
    intro s
    obtain ⟨b,hb⟩ := s.property
    exact ⟨b,Subtype.ext hb⟩)
  let := Fintype.ofFinite (Targets r f)
  have ht := (Nat.card_congr (Equiv.sigmaFiberEquiv (@proj r f))).trans hc
  rw [Nat.card_sigma] at ht
  simp_rw [fiber_card pr] at ht
  simpa [Nat.card_eq_fintype_card] using ht

end HexagonForms

-- HexagonForms.Mass
/-! A complete system of representatives can be any finite listing,
including imprimitive forms. No particular reduction convention is needed. -/
namespace HexagonForms
set_option maxHeartbeats 1200000

variable {I : Type}

structure Representatives (D : ℤ) (F : I → Form) : Prop where
  good : ∀ i, valid D (F i)
  cover : ∀ g, valid D g → ∃ i, Proper g (F i)
  unique : ∀ i j, Proper (F i) (F j) → i = j

abbrev Side (r : T) := {s : T // Compatible r s}
abbrev All (D : ℤ) := {s : T // size s = D}

def forget {r : T} {F : I → Form} (w : Σ i, Targets r (F i)) : Side r :=
  ⟨w.2.val,by
    obtain ⟨b,hb⟩ := w.2.property
    rw [← hb]
    have h := compatible b.val.1 b.val.2
    rw [b.property.1] at h
    exact h⟩

theorem class_bijection {r : T} {F : I → Form}
    (pr : Prim r) (rep : Representatives (size r) F) :
    Function.Bijective (forget (r := r) (F := F)) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : x.val = y.val := congrArg Subtype.val h
    obtain ⟨u,hu⟩ := x.property
    obtain ⟨v,hv⟩ := y.property
    have hw := inject (u.property.1.trans v.property.1.symm) (hu.trans (he.trans hv.symm))
    obtain ⟨a,b,c,d,det,h1,h2⟩ := coordinates (by rwa [u.property.1]) hw
    have hg := gram u.val.1 u.val.2 a b c d
    rw [h1,h2,v.property.2,u.property.2] at hg
    have ij := rep.unique i j ⟨a,b,c,d,det,hg.symm⟩
    subst j
    rw [show x=y from Subtype.ext he]
  · intro s
    obtain ⟨p,q,e,l⟩ := pair_exists r s.val s.property
    have pos : 0 < size r := by
      have hnorm : 0 ≤ size r := by
        dsimp [size]
        nlinarith only [sq_nonneg r.t,sq_nonneg r.a,sq_nonneg r.b,sq_nonneg (r.a+r.b)]
      by_contra k
      have hzero : size r = 0 := by omega
      unfold size at hzero
      have a := sq_nonneg r.a
      have b := sq_nonneg r.b
      have c := sq_nonneg r.t
      have d := sq_nonneg (r.a+r.b)
      have ha : r.a=0 := by nlinarith
      have hb : r.b=0 := by nlinarith
      have hc : r.t=0 := by nlinarith
      obtain ⟨f,hf⟩ := pr
      simp [eval,ha,hb,hc] at hf
    have valid' := valid_shape (by rwa [e] : 0 < size (right (wedge p q)))
    rw [e] at valid'
    obtain ⟨i,a,b,c,d,det,hg⟩ := rep.cover _ valid'
    have m := change_one p q det
    let z : Frames r (F i) := ⟨(lin p q a b, lin p q c d),congrArg right m |>.trans e,
      (gram p q a b c d).trans hg⟩
    have hz : other z = s.val := (congrArg left m).trans l
    exact ⟨⟨i,⟨s.val,z,hz⟩⟩,rfl⟩

noncomputable def hurwitz [Fintype I] (F : I → Form) : ℚ :=
  ∑ i : I, (2 : ℚ) / Nat.card (Aut (F i))

theorem side_card [Fintype I] {r : T} {F : I → Form} (pr : Prim r) (pos : 0 < size r)
    (rep : Representatives (size r) F) : (Nat.card (Side r) : ℚ) = 6 * hurwitz F := by
  have hfin (i : I) := mass pr pos (rep.good i)
  have : ∀ i, Finite (Targets r (F i)) := by
    intro i
    apply Nat.finite_of_card_ne_zero
    intro h
    have j := hfin i
    rw [h, zero_mul] at j
    contradiction
  rw [← Nat.card_eq_of_bijective _ (class_bijection pr rep),Nat.card_sigma,hurwitz,
    Nat.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have eq : (Nat.card (Targets r (F i)) : ℚ) * Nat.card (Aut (F i)) = 12 := by
    exact_mod_cast hfin i
  have hne : (Nat.card (Aut (F i)) : ℚ) ≠ 0 := by
    intro e
    rw [e,mul_zero] at eq
    contradiction
  rw [← mul_div_assoc,eq_div_iff hne,eq]
  norm_num

theorem norm_mod (s : T) :
    size s % 3 = 0 ∧ 3 ∣ s.a-s.b ∨ size s % 3 = 1 ∧ ¬ 3 ∣ s.a-s.b := by
  have h : size s = (s.a-s.b)^2 + 3*(s.t^2+(s.a+s.b)^2) := by dsimp [size]; ring
  generalize k : (s.a-s.b)/3 = m
  rw [h]
  generalize s.t^2 + (s.a+s.b)^2 = w
  generalize s.a-s.b = q at k ⊢
  have e : q=3*m ∨ q=3*m+1 ∨ q=3*m+2 := by omega
  rcases e with e|e|e
  · rw [e,show (3*m)^2=3*(3*m^2) by ring]; omega
  · rw [e,show (3*m+1)^2=3*(3*m^2+2*m)+1 by ring]; omega
  · rw [e,show (3*m+2)^2=3*(3*m^2+4*m+1)+1 by ring]; omega

def flip (s : T) : T := ⟨s.t,-s.a,-s.b⟩
theorem flip_size (s : T) : size (flip s) = size s := by dsimp [flip,size]; ring

def weight (D : ℤ) : ℚ := if 3 ∣ D then 1 else 1/2

theorem side_weight {r : T} (hf : Finite (Side r)) :
    weight (size r) * (Nat.card (All (size r)) : ℚ) = Nat.card (Side r) := by
  have a := norm_mod r
  unfold weight
  split
  next h =>
    let f : Side r → All (size r) := fun s => ⟨s.val,s.property.1.symm⟩
    have b : Function.Bijective f := by
      constructor
      · exact fun _ _ e => Subtype.ext (congrArg (fun z : All (size r) => z.val) e)
      · rintro ⟨s,e⟩
        have := norm_mod s
        exact ⟨⟨s,e.symm,by omega⟩,rfl⟩
    rw [Nat.card_eq_of_bijective f b,one_mul]
  next h =>
    let f : Side r ⊕ Side r → All (size r)
      | .inl s => ⟨s.val,s.property.1.symm⟩
      | .inr s => ⟨flip s.val,(flip_size s.val).trans s.property.1.symm⟩
    have dis {s t : Side r} (e : s.val = flip t.val) : False := by
      have hs := s.property.2
      have ht := t.property.2
      rw [e] at hs
      dsimp [flip] at hs
      omega
    have b : Function.Bijective f := by
      constructor
      · rintro (s|s) (t|t) e
        · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : All (size r) => z.val) e))
        · exact (dis (s:=s) (t:=t) (congrArg Subtype.val e)).elim
        · exact (dis (s:=t) (t:=s) (congrArg Subtype.val e.symm)).elim
        · have eq : flip s.val = flip t.val := congrArg Subtype.val e
          have ee := congrArg flip eq
          simp [flip] at ee
          exact congrArg Sum.inr (Subtype.ext (T.ext ee.1 ee.2.1 ee.2.2))
      · rintro ⟨s,e⟩
        have := norm_mod s
        by_cases j : 3 ∣ r.a-r.b-(s.a-s.b)
        · exact ⟨.inl ⟨s,e.symm,j⟩,rfl⟩
        · exact ⟨.inr ⟨flip s,by rw [flip_size,e],by
            dsimp [flip]
            have hr : (r.a-r.b)%3=1 ∨ (r.a-r.b)%3=2 := by omega
            have hs : (s.a-s.b)%3=1 ∨ (s.a-s.b)%3=2 := by omega
            rcases hr with hr|hr <;> rcases hs with hs|hs <;> omega⟩,
            Subtype.ext (show flip (flip s) = s by simp [flip])⟩
    rw [← Nat.card_eq_of_bijective f b, Nat.card_sum, Nat.cast_add]
    ring

theorem weighted_identity [Fintype I] {r : T} {F : I → Form} (pr : Prim r)
    (pos : 0 < size r) (rep : Representatives (size r) F) :
    weight (size r) * (Nat.card (All (size r)) : ℚ) = 6 * hurwitz F := by
  have fin (i : I) : Finite (Targets r (F i)) := by
    apply Nat.finite_of_card_ne_zero
    intro h
    have j := mass pr pos (rep.good i)
    rw [h,zero_mul] at j
    contradiction
  let _ : ∀ i, Fintype (Targets r (F i)) := fun _ => Fintype.ofFinite _
  have hf : Finite (Side r) := Finite.of_surjective _ (class_bijection pr rep).2
  rw [side_weight hf,side_card pr pos rep]

end HexagonForms

-- HexagonForms.Reduced
/-! Gauss reduction. The reduced forms of a positive discriminant −D form an explicit
finite complete system of proper representatives, and two sharp local obstructions
for Dickson's diagonal form are recorded. -/
namespace HexagonForms

set_option maxHeartbeats 1200000

/-- Gauss reduced positive forms: |B| ≤ A ≤ C, with B ≥ 0 when |B| = A or A = C. -/
def Reduced (D : ℤ) (f : Form) : Prop :=
  valid D f ∧ -f.A < f.B ∧ f.B ≤ f.A ∧ f.A ≤ f.C ∧ (f.A = f.C → 0 ≤ f.B)

instance (D : ℤ) : DecidablePred (Reduced D) := fun f =>
  inferInstanceAs (Decidable ((0 < f.A ∧ 4*f.A*f.C - f.B^2 = D) ∧ -f.A < f.B ∧
    f.B ≤ f.A ∧ f.A ≤ f.C ∧ (f.A = f.C → 0 ≤ f.B)))

abbrev ReducedForm (D : ℤ) := { f : Form // Reduced D f }

/-! Proper equivalence is an equivalence relation. -/

theorem change_comp (f : Form) (a b c d a' b' c' d' : ℤ) :
    change (change f a b c d) a' b' c' d' =
      change f (a*a'+c*b') (b*a'+d*b') (a*c'+c*d') (b*c'+d*d') := by
  ext <;> simp only [change, quad] <;> ring

theorem change_id (f : Form) : change f 1 0 0 1 = f := by
  ext <;> simp only [change, quad] <;> ring

theorem change_inv (f : Form) {a b c d : ℤ} (h : a*d-b*c=1) :
    change (change f a b c d) d (-b) (-c) a = f := by
  rw [change_comp, show a*d+c*(-b) = 1 by linarith, show b*d+d*(-b) = 0 by ring,
    show a*(-c)+c*a = 0 by ring, show b*(-c)+d*a = 1 by linarith, change_id]

theorem disc_change (f : Form) (a b c d : ℤ) :
    disc (change f a b c d) = (a*d-b*c)^2 * disc f := by
  simp only [disc, change, quad]
  ring

theorem proper_refl (f : Form) : Proper f f := ⟨1,0,0,1,by norm_num,change_id f⟩

theorem proper_symm {f g : Form} (h : Proper f g) : Proper g f := by
  obtain ⟨a,b,c,d,hd,rfl⟩ := h
  exact ⟨d,-b,-c,a,by linarith,change_inv f hd⟩

theorem proper_trans {f g h : Form} (p : Proper f g) (q : Proper g h) : Proper f h := by
  obtain ⟨a,b,c,d,hd,rfl⟩ := p
  obtain ⟨a',b',c',d',hd',rfl⟩ := q
  refine ⟨_,_,_,_,?_,(change_comp f a b c d a' b' c' d').symm⟩
  calc (a*a'+c*b')*(b*c'+d*d') - (b*a'+d*b')*(a*c'+c*d')
      = (a*d-b*c)*(a'*d'-b'*c') := by ring
    _ = 1 := by rw [hd,hd']; norm_num

theorem valid_pos_C {D : ℤ} {f : Form} (pos : 0 < D) (h : valid D f) : 0 < f.C := by
  obtain ⟨hA,hd⟩ := h
  unfold disc at hd
  refine not_le.1 fun hc => ?_
  nlinarith [sq_nonneg f.B, mul_nonpos_of_nonneg_of_nonpos hA.le hc]

/-! Finiteness: a reduced form lies in an explicit box. -/

theorem reduced_bounds {D : ℤ} {f : Form} (h : Reduced D f) :
    1 ≤ f.A ∧ f.A ≤ D ∧ -D ≤ f.B ∧ f.B ≤ D ∧ 1 ≤ f.C ∧ f.C ≤ D := by
  obtain ⟨⟨hA,hd⟩,h1,h2,h3,_⟩ := h
  unfold disc at hd
  have hB : f.B^2 ≤ f.A^2 := by nlinarith
  have hAC : f.A*f.A ≤ f.A*f.C := mul_le_mul_of_nonneg_left h3 hA.le
  have k : 3*f.A^2 ≤ D := by nlinarith
  have kA : f.A ≤ D := by nlinarith
  have kC : f.C ≤ D := by
    have : 0 ≤ f.C*(f.A-1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨by omega,kA,by omega,by omega,by omega,kC⟩

/-- All candidate forms with 1 ≤ A ≤ D, −D ≤ B ≤ D and 1 ≤ C ≤ D. -/
def box (D : ℤ) : Finset Form :=
  ((Finset.Icc 1 D ×ˢ Finset.Icc (-D) D) ×ˢ Finset.Icc 1 D).image
    (fun p => ⟨p.1.1,p.1.2,p.2⟩)

theorem mem_reduced_list (D : ℤ) (f : Form) :
    f ∈ (box D).filter (Reduced D) ↔ Reduced D f := by
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨a1,a2,b1,b2,c1,c2⟩ := reduced_bounds h
  exact Finset.mem_image.2 ⟨((f.A,f.B),f.C),Finset.mem_product.2
    ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨a1,a2⟩,Finset.mem_Icc.2 ⟨b1,b2⟩⟩,
      Finset.mem_Icc.2 ⟨c1,c2⟩⟩,rfl⟩

instance (D : ℤ) : Fintype (ReducedForm D) :=
  Fintype.subtype ((box D).filter (Reduced D)) (mem_reduced_list D)

theorem reduced_empty {D : ℤ} (h : D ≤ 0) : IsEmpty (ReducedForm D) := by
  refine ⟨fun f => ?_⟩
  have := reduced_bounds f.property
  omega

/-! Existence: every positive form reduces. -/

theorem reduce_exists {D : ℤ} (pos : 0 < D) (n : ℕ) :
    ∀ f : Form, valid D f → f.A.toNat = n → ∃ g, Reduced D g ∧ Proper f g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf hn
  obtain ⟨hA,hd⟩ := hf
  have h2A : 0 < 2*f.A := by linarith
  have hdiv := Int.mul_ediv_add_emod (f.A-f.B) (2*f.A)
  have hr0 := Int.emod_nonneg (f.A-f.B) h2A.ne'
  have hr1 := Int.emod_lt_of_pos (f.A-f.B) h2A
  generalize (f.A-f.B)/(2*f.A) = q at hdiv
  generalize (f.A-f.B)%(2*f.A) = r at hdiv hr0 hr1
  -- Shift B into (−A, A] without changing A.
  have p1 : Proper f (change f 1 0 q 1) := ⟨1,0,q,1,by ring,rfl⟩
  generalize e1 : change f 1 0 q 1 = f1 at p1
  have e1A : f1.A = f.A := by rw [← e1]; simp only [change, quad]; ring
  have e1B : f1.B = f.A - r := by rw [← e1]; simp only [change, quad]; linarith
  have hv1 : valid D f1 := ⟨by rw [e1A]; exact hA,by rw [← e1,disc_change,hd]; ring⟩
  have hC1 := valid_pos_C pos hv1
  -- The swap (A, B, C) ↦ (C, −B, A).
  have p2 : Proper f1 (change f1 0 (-1) 1 0) := ⟨0,-1,1,0,by norm_num,rfl⟩
  generalize e2 : change f1 0 (-1) 1 0 = f2 at p2
  have e2A : f2.A = f1.C := by rw [← e2]; simp only [change, quad]; ring
  have e2B : f2.B = -f1.B := by rw [← e2]; simp only [change, quad]; ring
  have e2C : f2.C = f1.A := by rw [← e2]; simp only [change, quad]; ring
  have hv2 : valid D f2 := ⟨by rw [e2A]; exact hC1,by rw [← e2,disc_change,hv1.2]; ring⟩
  rcases lt_trichotomy f1.A f1.C with hlt|heq|hgt
  · exact ⟨f1,⟨hv1,by omega,by omega,hlt.le,fun h => absurd h hlt.ne⟩,p1⟩
  · by_cases hB : 0 ≤ f1.B
    · exact ⟨f1,⟨hv1,by omega,by omega,heq.le,fun _ => hB⟩,p1⟩
    · exact ⟨f2,⟨hv2,by omega,by omega,by omega,fun _ => by omega⟩,proper_trans p1 p2⟩
  · obtain ⟨g,hg,p3⟩ := ih f2.A.toNat (by omega) f2 hv2 rfl
    exact ⟨g,hg,proper_trans p1 (proper_trans p2 p3)⟩

/-! Uniqueness: distinct reduced forms are properly inequivalent. -/

theorem quad_lower {f : Form} (h1 : -f.A < f.B) (h2 : f.B ≤ f.A) (x y : ℤ) :
    f.A * |x|^2 - f.A * |x| * |y| + f.C*|y|^2 ≤ quad f x y := by
  have hB : |f.B| ≤ f.A := abs_le.2 ⟨by linarith,h2⟩
  have e : |f.B*x*y| = |f.B| * |x| * |y| := by rw [abs_mul,abs_mul]
  have l : -|f.B*x*y| ≤ f.B*x*y := neg_abs_le _
  have m : |f.B| * |x| * |y| ≤ f.A * |x| * |y| := by
    have := mul_nonneg (abs_nonneg x) (abs_nonneg y)
    nlinarith
  unfold quad
  rw [sq_abs,sq_abs]
  linarith

theorem quad_ge_C {D : ℤ} {f : Form} (h : Reduced D f) (x : ℤ) {y : ℤ} (hy : y ≠ 0) :
    f.C ≤ quad f x y := by
  obtain ⟨⟨hA,_⟩,h1,h2,h3,_⟩ := h
  have q := quad_lower h1 h2 x y
  have hv : 1 ≤ |y| := Int.one_le_abs hy
  have hv2 : 1 ≤ |y|^2 := by nlinarith
  have hC : f.C ≤ f.C*|y|^2 := by nlinarith
  by_cases hx : x = 0
  · subst hx
    simp only [abs_zero] at q
    linarith
  · have hu : 1 ≤ |x| := Int.one_le_abs hx
    have huv : 1 ≤ |x| * |y| := by nlinarith
    have k1 : f.A ≤ f.A*(|x| * |y|) := by nlinarith
    have k2 : f.C - f.A ≤ (f.C-f.A)*|y|^2 := by nlinarith
    nlinarith [sq_nonneg (|x|-|y|), mul_nonneg hA.le (sq_nonneg (|x|-|y|))]

theorem reduced_unique {D : ℤ} {f g : Form} (hf : Reduced D f) (hg : Reduced D g)
    (p : Proper f g) : f = g := by
  obtain ⟨a,b,c,d,hdet,e⟩ := p
  have gA : quad f a b = g.A := congrArg Form.A e
  have gB : 2*f.A*a*c + f.B*(a*d+b*c) + 2*f.C*b*d = g.B := congrArg Form.B e
  have e' : change g d (-b) (-c) a = f := by rw [← e]; exact change_inv f hdet
  have fA : quad g d (-b) = f.A := congrArg Form.A e'
  obtain ⟨⟨fA0,fD⟩,f1,f2,f3,f4⟩ := hf
  obtain ⟨⟨gA0,gD⟩,g1,g2,g3,g4⟩ := hg
  by_cases hb : b = 0
  · subst hb
    have had : a*d = 1 := by linarith
    have ha : a = 1 ∨ a = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]
    have ha2 : a^2 = 1 := by rcases ha with rfl|rfl <;> norm_num
    have hA : g.A = f.A := by
      rw [← gA]
      simp only [quad]
      linear_combination f.A*ha2
    have hB : g.B - f.B = 2*f.A*(a*c) := by
      rw [← gB, show a*d+0*c = 1 by linarith]
      ring
    have t1 : a*c < 1 := by
      refine not_le.1 fun k => ?_
      nlinarith [mul_le_mul_of_nonneg_left k fA0.le]
    have t2 : -1 < a*c := by
      refine not_le.1 fun k => ?_
      nlinarith [mul_le_mul_of_nonneg_left k fA0.le]
    have t : a*c = 0 := by omega
    have hc : c = 0 := by
      rcases mul_eq_zero.1 t with h|h
      · rcases ha with h'|h' <;> omega
      · exact h
    subst hc
    subst e
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      ext <;> simp only [change, quad] <;> ring
  · have k1 := quad_ge_C ⟨⟨fA0,fD⟩,f1,f2,f3,f4⟩ a hb
    have k2 := quad_ge_C ⟨⟨gA0,gD⟩,g1,g2,g3,g4⟩ d (neg_ne_zero.2 hb)
    have hA : f.A = g.A := by linarith
    have hf' : f.A = f.C := by linarith
    have hg' : g.A = g.C := by linarith
    have b1 := f4 hf'
    have b2 := g4 hg'
    unfold disc at fD gD
    have sq : (f.B-g.B)*(f.B+g.B) = 0 := by
      rw [← hf',← hg',← hA] at *
      nlinarith
    have hB : f.B = g.B := by
      rcases mul_eq_zero.1 sq with k|k <;> linarith
    exact Form.ext hA hB (by linarith)

theorem reduced_representatives {D : ℤ} (pos : 0 < D) :
    Representatives D (Subtype.val : ReducedForm D → Form) where
  good i := i.property.1
  cover g hg := by
    obtain ⟨f,hf,p⟩ := reduce_exists pos _ g hg rfl
    exact ⟨⟨f,hf⟩,p⟩
  unique i j p := Subtype.ext (reduced_unique i.property j.property p)

/-! Local obstructions for Dickson's diagonal form x² + 3y² + 3z². -/

theorem square_mod_three (x : ℤ) :
    x%3=0 ∧ x^2%9=0 ∨ x%3≠0 ∧ x^2%3=1 := by
  generalize h : x/3=m
  have e : x = 3*m ∨ x = 3*m+1 ∨ x = 3*m+2 := by omega
  rcases e with e|e|e <;> rw [e]
  · refine Or.inl ⟨by omega,?_⟩
    rw [show (3*m)^2 = 9*m^2 by ring]
    omega
  · refine Or.inr ⟨by omega,?_⟩
    rw [show (3*m+1)^2 = 3*(3*m^2+2*m)+1 by ring]
    omega
  · refine Or.inr ⟨by omega,?_⟩
    rw [show (3*m+2)^2 = 3*(3*m^2+4*m+1)+1 by ring]
    omega

theorem no_diag_mod_three {D : ℤ} (h : D % 3 = 2) :
    ¬ ∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = D := by
  rintro ⟨x,y,z,hs⟩
  rcases square_mod_three x with ⟨_,k⟩|⟨_,k⟩ <;> omega

theorem diag_nine_descent {D : ℤ} (h9 : 9 ∣ D) :
    (∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = D) ↔
      (∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = D / 9) := by
  obtain ⟨k,rfl⟩ := h9
  rw [show 9*k/9 = k by omega]
  constructor
  · rintro ⟨x,y,z,hs⟩
    rcases square_mod_three x with ⟨hx,_⟩|⟨_,kx⟩
    · obtain ⟨a,rfl⟩ : ∃ a, x = 3*a := ⟨x/3,by omega⟩
      have h1 : 3*a^2 + y^2 + z^2 = 3*k := by linarith
      rcases square_mod_three y with ⟨hy,_⟩|⟨_,ky⟩ <;>
        rcases square_mod_three z with ⟨hz,_⟩|⟨_,kz⟩
      · obtain ⟨b,rfl⟩ : ∃ b, y = 3*b := ⟨y/3,by omega⟩
        obtain ⟨c,rfl⟩ : ∃ c, z = 3*c := ⟨z/3,by omega⟩
        exact ⟨a,b,c,by linarith⟩
      all_goals omega
    · omega
  · rintro ⟨x,y,z,hs⟩
    exact ⟨3*x,3*y,3*z,by linear_combination 9*hs⟩

end HexagonForms

-- HexagonForms
/-!
Direct correspondence for Kurz II.11 (5). The existence input is just
a representation by Dickson's diagonal ternary form. It need not be primitive.
-/
namespace HexagonForms

theorem square_mod_four (x : ℤ) :
    x%2=0 ∧ x^2%4=0 ∨ x%2=1 ∧ x^2%4=1 := by
  generalize h : x/2=m
  by_cases e : x%2=0
  · refine Or.inl ⟨e,?_⟩
    rw [show x = 2*m by omega, show (2*m)^2 = 4*m^2 by ring]
    omega
  · refine Or.inr ⟨by omega,?_⟩
    rw [show x = 2*m+1 by omega, show (2*m+1)^2 = 4*(m^2+m)+1 by ring]
    omega

theorem seed {D : ℤ} (pos : 0 < D) (res : D%4=0 ∨ D%4=3)
    (h9 : ¬9 ∣ D) (diag : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D) :
    ∃ r, Prim r ∧ size r = D := by
  obtain ⟨x,y,z,h⟩ := diag
  have e : x%2=y%2 ∨ x%2=z%2 := by
    have := square_mod_four x
    have := square_mod_four y
    have := square_mod_four z
    omega
  have aux (a b : ℤ) (he : x%2=a%2) (hs : x^2+3*a^2+3*b^2=D) :
      ∃ r, Prim r ∧ size r = D := by
    let u : T := ⟨b,(x-a)/2,a⟩
    have hu : size u = D := by
      have hk : x = 2*((x-a)/2)+a := by omega
      dsimp [u,size]
      linear_combination hs - (x+2*((x-a)/2)+a)*hk
    rw [← hu] at pos h9 ⊢
    exact primitive_seed _ pos h9
  rcases e with e|e
  · exact aux y z e h
  · exact aux z y e (by linarith)

/-- The bijection itself, expressed without an orbit quotient. -/
theorem bijection {D : ℤ} {I : Type} {F : I → Form}
    (pos : 0 < D) (res : D%4=0 ∨ D%4=3) (h9 : ¬9 ∣ D)
    (diag : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D) (rep : Representatives D F) :
    ∃ r, Prim r ∧ size r = D ∧
      Function.Bijective (forget (r := r) (F := F)) ∧
      ∀ i, Nat.card (Targets r (F i)) * Nat.card (Aut (F i)) = 12 := by
  obtain ⟨r,hp,rfl⟩ := seed pos res h9 diag
  exact ⟨r,hp,rfl,class_bijection hp rep,fun i => mass hp pos (rep.good i)⟩

/-- The counting identity for any complete finite system of proper
representatives, with the Hurwitz weight defined by proper automorphisms. -/
theorem identity {D : ℤ} {I : Type} [Fintype I] {F : I → Form}
    (pos : 0 < D) (res : D%4=0 ∨ D%4=3) (h9 : ¬9 ∣ D)
    (diag : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D) (rep : Representatives D F) :
    weight D * (Nat.card (All D) : ℚ) = 6 * hurwitz F := by
  obtain ⟨r,hp,rfl⟩ := seed pos res h9 diag
  exact weighted_identity hp pos rep

/-- The bijection for the explicit finite list of Gauss reduced forms. -/
theorem bijection_reduced {D : ℤ} (pos : 0 < D) (res : D%4=0 ∨ D%4=3) (h9 : ¬9 ∣ D)
    (diag : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D) :
    ∃ r, Prim r ∧ size r = D ∧
      Function.Bijective (forget (r := r) (F := (Subtype.val : ReducedForm D → Form))) ∧
      ∀ i : ReducedForm D, Nat.card (Targets r i.val) * Nat.card (Aut i.val) = 12 :=
  bijection pos res h9 diag (reduced_representatives pos)

/-- The counting identity summed over the Gauss reduced forms of discriminant −D. -/
theorem identity_reduced {D : ℤ} (pos : 0 < D) (res : D%4=0 ∨ D%4=3) (h9 : ¬9 ∣ D)
    (diag : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D) :
    weight D * (Nat.card (All D) : ℚ) = 6 * hurwitz (Subtype.val : ReducedForm D → Form) :=
  identity pos res h9 diag (reduced_representatives pos)

end HexagonForms

#print axioms HexagonForms.bijection
#print axioms HexagonForms.content
#print axioms HexagonForms.identity
