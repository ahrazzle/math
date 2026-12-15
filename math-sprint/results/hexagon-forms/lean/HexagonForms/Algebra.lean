module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-! Two Eisenstein coordinates in the norm-Euclidean quaternion order. -/
@[expose] public section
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
