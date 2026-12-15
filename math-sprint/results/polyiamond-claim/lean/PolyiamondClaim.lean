module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Scalar and finite steps for the classification of maximum-area polyiamonds. -/
@[expose] public section
namespace PolyiamondClaim

/-- Four times the potential. -/
def psi4 (n a b c i : ℤ) : ℤ :=
  4*(n+a*b+b*c+c*a)-(n-1)^2+1-i^2

def top (n : ℤ) : ℤ := (n^2+10*n+4)/12

theorem transfer (n a b c i : ℤ) :
    psi4 n (a-1) (b+1) c i - psi4 n a b c i = 4*(a-b-1) := by
  unfold psi4
  ring

theorem almost_balanced {n a b c i : ℤ}
    (near : 4*top n - 4 ≤ psi4 n a b c i)
    (bound : psi4 n (a-1) (b+1) c i ≤ 4*top n) : a ≤ b+2 := by
  linarith [transfer n a b c i]

theorem strip_affine {n a b c i : ℤ} (hs : a+b+c=n-1) :
    psi4 (n+2) (a+1) (b+1) c i = psi4 n a b c i + 4*(2+c) := by
  unfold psi4
  rw [show n = a+b+c+1 by omega]
  ring

theorem inherit {a₀ a₁ a₂ p h : ℝ}
    (lower : a₀ ≤ p) (upper : a₂ ≤ p+2*h)
    (eq : a₁ = p+h) (conv : 2*a₁ ≤ a₀+a₂) : a₀ = p ∧ a₂ = p+2*h := by
  constructor <;> linarith

theorem six_step {n a b c i : ℤ} (hs : a+b+c=n-1) :
    4*top (n+6) - psi4 (n+6) (a+2) (b+2) (c+2) i =
    4*top n - psi4 n a b c i := by
  have h : top (n+6) = top n + (n+8) := by
    unfold top
    rw [show (n+6)^2 + 10*(n+6)+4 = n^2+10*n+4+(n+8)*12 by ring,
      Int.add_mul_ediv_right _ _ (by decide : (12:ℤ) ≠ 0)]
  rw [h]
  unfold psi4
  rw [show n = a+b+c+1 by omega]
  ring

/-- On any path through both branch cells, count blocks for one bipartition
color. A nonempty middle word permits two mergers. An empty one permits one. -/
theorem double_branch {x y z w m : ℕ}
    (h : x+m+z ≤ 4) (k : y+m+w ≤ 4)
    (_h0 : m=0 → x+z ≤ 3) (k0 : m=0 → y+w ≤ 3) :
    x+y+z+w+m ≤ 7 := by
  omega

theorem long_run {n a b c leaves tip count blocks : ℤ}
    (hn : 85 ≤ n) (hs : a+b+c=n-1)
    (hab : a ≤ b+2) (hac : a ≤ c+2)
    (hl : leaves ≤ 4) (ht : 0 ≤ tip)
    (hm : count=n-leaves-2*a+tip)
    (hb : blocks ≤ 14) : 3*blocks < 2*count := by
  omega

abbrev Pt := ℤ × ℤ
def det (p q : Pt) : ℤ := p.1*q.2 - p.2*q.1
def dot (p q : Pt) : ℤ := p.1*q.1 + p.2*q.2

/-- Whole oriented supporting edge, including any collinear points. -/
def supports (V : List Pt) (p q : Pt) : Bool :=
  p != q && V.all fun x =>
    let d := det (q-p) (x-p)
    decide (0 < d ∨ d = 0 ∧ dot (x-p) (x-q) ≤ 0)

def twiceArea (V : List Pt) : ℤ :=
  let W := V.eraseDups
  (W.map fun p => (W.map fun q => if supports W p q then det p q else 0).sum).sum

def step (x : Pt) (k : ℕ) : Pt := if k%2=0 then x else -x

def positions (v : Pt) : List Pt → List Pt
  | [] => [v]
  | w :: rest => v :: positions (v.1+w.1,v.2+w.2) rest

def zig (k : ℕ) := twiceArea (positions (0,0) [(1,0),step (0,1) k,step (1,0) (k/2),
   step (0,1) (k/4)])

def fork (k : ℕ) := twiceArea (positions (0,0) [(1,0),step (0,1) k,step (1,0) (k/2),
   step (-1,1) (k/4),step (1,0) (k/8)])

set_option maxHeartbeats 5000000 in
theorem zig_bound : ∀ k : Fin 8, zig k.val < 4 := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem fork_bound : ∀ k : Fin 16, fork k.val < 7 := by decide +kernel

end PolyiamondClaim
