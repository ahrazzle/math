module
public import HexagonForms.Frames
public import HexagonForms.Plane

/-! The two actions on frames, using proper changes of variables. -/
@[expose] public section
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
