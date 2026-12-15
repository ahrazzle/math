module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Floor.BigOperators
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

-- GroemerDisks.Hex
noncomputable section
namespace GroemerDisks
set_option maxHeartbeats 2500000

/-! The discrete twice-area of a positively oriented triangular face is 1.
A path records its axial displacement and the determinant sum along its steps. -/

def form (x y z : ℤ) := x^2+3*y^2+3*z^2

private theorem sq3 (x : ℤ) :
    (x^2 % 3 = 0 ∧ x%3 = 0) ∨ x^2%3 = 1 := by
  rw [sq, Int.mul_emod]
  have h : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> decide

/-- The only descent needed for the exceptional obstruction. -/
theorem form_descent {x y z m : ℤ} (h : form x y z = 9*m) :
    form (x/3) (y/3) (z/3) = m := by
  unfold form at *
  have hx : x = 3*(x/3) := by rcases sq3 x with h|h <;> omega
  have hs : 3*(x/3)^2 + y^2 + z^2 = 3*m := by
    rw [hx] at h
    linarith
  have hh : y = 3*(y/3) ∧ z = 3*(z/3) := by
    rcases sq3 y with hy|hy <;> rcases sq3 z with hz|hz <;> omega
  rw [hh.1,hh.2] at hs
  linarith

theorem no_form (x y z m : ℤ) (j : ℕ) : form x y z ≠ 9^j*(3*m+2) := by
  induction j generalizing x y z with
  | zero =>
    simp only [pow_zero,one_mul,form]
    rcases sq3 x with h|h <;> omega
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact fun h => ih _ _ _ (form_descent h)

structure Walk where
  x : ℤ
  y : ℤ
  t : ℤ
  deriving DecidableEq

def merge (u v : Walk) : Walk :=
  ⟨u.x+v.x,u.y+v.y,u.t+v.t+u.x*v.y-u.y*v.x⟩

theorem merge_assoc (u v w : Walk) :
    merge (merge u v) w = merge u (merge v w) := by
  simp only [merge, Walk.mk.injEq]
  constructor
  · ring
  constructor <;> ring

def loop (n : ℤ) : Walk := ⟨0,0,n⟩

def dir (i : ℤ) : Walk :=
   match i%6 with
   | 0 => ⟨1,0,0⟩
   | 1 => ⟨0,1,0⟩
   | 2 => ⟨-1,1,0⟩
   | 3 => ⟨-1,0,0⟩
   | 4 => ⟨0,-1,0⟩
   | _ => ⟨1,-1,0⟩

theorem dir_congr {i j : ℤ} (h : i%6=j%6) : dir i=dir j := by
  unfold dir
  rw [h]

theorem dir_corners (i : ℤ) :
    merge (dir i) (dir (i+3)) = loop 0 ∧
    merge (dir i) (merge (dir (i+2)) (dir (i+4))) = loop 1 := by
  have h : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 := by omega
  rcases h with h|h|h|h|h|h <;>
    rw [dir_congr (show i%6=(i%6)%6 by omega),
        dir_congr (show (i+2)%6=(i%6+2)%6 by omega),
        dir_congr (show (i+3)%6=(i%6+3)%6 by omega),
        dir_congr (show (i+4)%6=(i%6+4)%6 by omega), h] <;> decide

def trace : List ℤ → Walk
  | [] => loop 0
  | a::l => merge (dir a) (trace l)

theorem trace_append (u v : List ℤ) :
    trace (u++v)=merge (trace u) (trace v) := by
  induction u with
  | nil => simp [trace,loop,merge]
  | cons a l ih => simp only [List.cons_append,trace,ih,merge_assoc]

def ray (v : Walk) (n : ℤ) : Walk := ⟨n*v.x,n*v.y,0⟩

theorem trace_run (i : ℤ) (n : ℕ) :
    trace (List.replicate n i) = ray (dir i) n := by
  have h0 : (dir i).t = 0 := by unfold dir; split <;> rfl
  induction n with
  | zero => simp [trace,loop,ray]
  | succ n ih =>
    simp only [List.replicate_succ,trace,ih,ray,merge,Walk.mk.injEq,h0,
      Nat.cast_succ]
    constructor
    · ring
    constructor <;> ring

theorem loop_rotate {v w : Walk} {n : ℤ} (h : merge v w = loop n) :
    merge w v = loop n := by
  simp only [merge,loop,Walk.mk.injEq] at *
  obtain ⟨hx,hy,ht⟩ := h
  exact ⟨by omega,by omega,by
    rw [show w.x= -v.x by omega,show w.y= -v.y by omega] at ht ⊢; linarith⟩

/-- The determinant identity for any six consecutive blocks. Empty
directions and vanishing sides are allowed. -/
theorem hex_identity (a b c d e f T : ℤ)
    (h : merge (ray (dir 0) a) (merge (ray (dir 1) b) (merge (ray (dir 2) c)
      (merge (ray (dir 3) d) (merge (ray (dir 4) e) (ray (dir 5) f))))) = loop T) :
    (a+b+c+d+e+f)^2 - 6*T = form (a+c-2*e) (a-c) (a-d) := by
  have hd0 : dir 0 = ⟨1,0,0⟩ := rfl
  have hd1 : dir 1 = ⟨0,1,0⟩ := rfl
  have hd2 : dir 2 = ⟨-1,1,0⟩ := rfl
  have hd3 : dir 3 = ⟨-1,0,0⟩ := rfl
  have hd4 : dir 4 = ⟨0,-1,0⟩ := rfl
  have hd5 : dir 5 = ⟨1,-1,0⟩ := rfl
  simp only [hd0,hd1,hd2,hd3,hd4,hd5,merge,ray,loop,Walk.mk.injEq] at h
  obtain ⟨hx,hy,ht⟩ := h
  rw [← ht,show e=b+a-d by linarith,show f=c-a+d by linarith,form]
  ring

private theorem strip (u : List ℤ) (k : ℤ)
    (hs : u.Pairwise (· ≤ ·)) (hb : ∀ i ∈ u, k ≤ i ∧ i ≤ 6) :
    ∃ n v, u = List.replicate n k ++ v ∧ v.Pairwise (· ≤ ·) ∧
      (∀ i ∈ v, k+1 ≤ i ∧ i ≤ 6) := by
  induction u with
  | nil => exact ⟨0,[],rfl,hs,by simp⟩
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.pairwise_cons.mp hs
    by_cases h : a=k
    · obtain ⟨n,v,he,hv,hc⟩ := ih hu (fun i hi => hb i (by simp [hi]))
      exact ⟨n+1,v,by simp [List.replicate_succ,h,he],hv,hc⟩
    refine ⟨0,a::u,rfl,hs,?_⟩
    intro i hi
    have h1 := hb i hi
    have h2 := hb a (by simp)
    rcases List.mem_cons.mp hi with rfl|hm
    · omega
    have := ha i hm
    omega

theorem trace_form {u : List ℤ} (hs : u.Pairwise (· ≤ ·))
    (hb : ∀ i ∈ u, 0 ≤ i ∧ i ≤ 6) {T : ℤ} (ht : trace u = loop T) :
    ∃ x y z : ℤ, (u.length : ℤ)^2-6*T = form x y z := by
  obtain ⟨a,v,rfl,h1,h2⟩ := strip u 0 hs hb
  obtain ⟨b,w,rfl,h3,h4⟩ := strip v 1 h1 h2
  obtain ⟨c,p,rfl,h5,h6⟩ := strip w 2 h3 h4
  obtain ⟨d,q,rfl,h7,h8⟩ := strip p 3 h5 h6
  obtain ⟨e,r,rfl,h9,h10⟩ := strip q 4 h7 h8
  obtain ⟨f,s,rfl,h11,h12⟩ := strip r 5 h9 h10
  obtain ⟨g,l,rfl,_,h14⟩ := strip s 6 h11 h12
  have hl : l=[] := by
    cases l with
    | nil => rfl
    | cons i l => have := h14 i (by simp); omega
  subst l
  simp only [List.append_nil,trace_append,trace_run] at ht
  simp only [← merge_assoc] at ht
  have hv := loop_rotate ht
  have hr : merge (ray (dir 6) g) (ray (dir 0) a) = ray (dir 0) ((a:ℤ)+g) := by
    have hg : dir 6 = ⟨1,0,0⟩ := rfl
    have ha : dir 0 = ⟨1,0,0⟩ := rfl
    simp [hg,ha,merge,ray,add_comm]
  simp only [← merge_assoc] at hv
  rw [hr] at hv
  simp only [merge_assoc] at hv
  have he := hex_identity _ _ _ _ _ _ _ hv
  refine ⟨(a:ℤ)+g+c-2*e, (a:ℤ)+g-c, (a:ℤ)+g-d, ?_⟩
  simpa only [List.length_append,List.length_replicate,List.length_nil,
    Nat.cast_add,Nat.cast_zero,add_zero,add_assoc,add_left_comm,add_comm] using he

end GroemerDisks
end

-- GroemerDisks.Core
/-! Quantitative steps of the disk hull argument. The geometric construction of
the data is external. The indices of Layers are count, perimeter allowance and
total positive curvature. A join encodes siblings with the correction of three. -/
namespace GroemerDisks

set_option maxHeartbeats 900000
open Real Set

def cap (x : ℕ) := (x+3)^2+3

theorem join_count (x y : ℕ) : cap x + cap y ≤ cap (x+y+3) := by
  unfold cap
  nlinarith [Nat.zero_le (x*y), Nat.zero_le x, Nat.zero_le y]

theorem peel_count {m s b x k : ℕ} (h : 12*m ≤ cap x)
    (hs : s ≤ b) (hp : x+6 ≤ b+k) : 12*(s+m) ≤ cap (b+k) := by
  have ht := Nat.pow_le_pow_left (show x+3+6 ≤ b+k+3 by omega) 2
  unfold cap at *
  nlinarith

inductive Layers : ℕ → ℕ → ℕ → Prop where
  | point : Layers 1 0 0
  | outside (s b : ℕ) (h : s ≤ b) : Layers s b 0
  | join {n m b c r t : ℕ} : Layers n b r → Layers m c t →
      Layers (n+m) (b+c+3) (r+t)
  | peel {m s b c k r : ℕ} : Layers m c r → s ≤ b → c+6 ≤ b+k →
      Layers (s+m) b (k+r)

theorem isoperimetric {n b r : ℕ} (h : Layers n b r) : 12*n ≤ cap (b+r) := by
  induction h with
  | point => decide
  | outside s b hs =>
    unfold cap
    have sq : 6*b ≤ b^2+9 := by
      have H : 0 ≤ ((b : ℤ)-3)^2 := sq_nonneg _
      have : 6*(b : ℤ) ≤ (b : ℤ)^2+9 := by nlinarith
      exact_mod_cast this
    nlinarith
  | @join n m b c r t _ _ ih jh =>
    rw [show b+c+3+(r+t)=b+r+(c+t)+3 by omega, Nat.mul_add]
    exact (Nat.add_le_add ih jh).trans (join_count _ _)
  | peel _ hs hp ih => exact peel_count ih hs (by omega)

/-- List of (signed interior curvature, sum of normalized crossing errors).
Each crossing face is used at most once in the paper construction. -/
def budget (data : List (ℤ × ℝ)) : ℝ := (data.map Prod.snd).sum
def charge (data : List (ℤ × ℝ)) : ℕ := (data.map (fun p => p.1.toNat)).sum

theorem curvature_cost (data : List (ℤ × ℝ))
    (h : ∀ p ∈ data, |(p.1 : ℝ)| ≤ p.2) : (charge data : ℝ) ≤ budget data := by
  induction data with
  | nil => simp [charge, budget]
  | cons p l ih =>
    have h1 := h p (List.mem_cons_self ..)
    have h2 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have ht : (p.1.toNat : ℝ) ≤ |(p.1 : ℝ)| := by
      rcases le_total 0 p.1 with hp | hp
      · rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hp]
        exact le_abs_self _
      · rw [Int.toNat_eq_zero.mpr hp, Nat.cast_zero]
        exact abs_nonneg _
    simpa [budget, charge] using add_le_add (ht.trans h1) h2

/-- Integer alternatives for any E at most L+1. The first branch is the square
case excluded geometrically. The second requires a flat development. -/
theorem last_step {n b L : ℕ} {E : ℝ} (data : List (ℤ × ℝ))
    (h : Layers n b (charge data)) (hl : (L+2)^2+3 < 12*n)
    (hc : ∀ p ∈ data, |(p.1 : ℝ)| ≤ p.2)
    (he : b + 2 * budget data ≤ E) (hu : E ≤ L+1) :
    (b+1=L ∧ charge data=1 ∧ E=L+1 ∧ budget data=1) ∨
    (b=L ∧ charge data=0 ∧ 2*budget data ≤ 1) ∨
    (b=L+1 ∧ charge data=0 ∧ E=L+1 ∧ budget data=0) := by
  have h0 := isoperimetric h
  unfold cap at h0
  have hlo : L ≤ b + charge data := by
    by_contra! hf
    have := Nat.pow_le_pow_left (show b+charge data+3 ≤ L+2 by omega) 2
    omega
  have hcost := curvature_cost data hc
  have hhi : b + 2*charge data ≤ L+1 := by
    have : (b : ℝ) + 2*(charge data : ℝ) ≤ (L : ℝ)+1 := by linarith
    exact_mod_cast this
  rcases lt_trichotomy b L with h1 | h1 | h1
  · have hb : b+1=L := by omega
    have hr : charge data = 1 := by omega
    have hb' : (b : ℝ)+1 = L := by exact_mod_cast hb
    rw [hr, Nat.cast_one] at hcost
    exact .inl ⟨hb,hr,by linarith,by linarith⟩
  · exact .inr (.inl ⟨h1,by omega,by subst b; linarith⟩)
  · have hb : b=L+1 := by omega
    have hr : charge data = 0 := by omega
    have hb' : (b : ℝ) = L+1 := by exact_mod_cast hb
    rw [hr, Nat.cast_zero] at hcost
    exact .inr (.inr ⟨hb,hr,by linarith,by linarith⟩)


noncomputable def tangentGap (t x : ℝ) := (2-t*cos x)/sin x - (2+t*(x-π/2))

private theorem slope {t x : ℝ} (hx : x ∈ Ioo 0 π) :
    HasDerivAt (tangentGap t) ((t*cos x^2-2*cos x)/sin x^2) x := by
  have hs := sin_pos_of_mem_Ioo hx
  have h1 := ((hasDerivAt_cos x).const_mul t).const_sub 2
  have h2 := (((hasDerivAt_id' x).sub_const (π/2)).const_mul t).const_add 2
  refine ((h1.div (hasDerivAt_sin x) hs.ne').sub h2).congr_deriv ?_
  change ((-(t * -sin x) * sin x - (2-t*cos x)*cos x)/sin x^2 - t*1) = _
  rw [sub_eq_iff_eq_add, div_add' _ _ _ (pow_ne_zero 2 hs.ne')]
  congr 1
  ring

private theorem secant {t a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π) :
    ∃ x ∈ Ioo a b, (t*cos x^2-2*cos x)/sin x^2 =
      (tangentGap t b - tangentGap t a)/(b-a) := by
  refine exists_hasDerivAt_eq_slope (tangentGap t) _ hab ?_ ?_
  · intro x hx
    exact (slope (t := t) (x := x) ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩).continuousAt.continuousWithinAt
  · intro x hx
    exact slope ⟨ha.trans hx.1, hx.2.trans hb⟩

/-- The sharp tangent inequality for the capped cotangent sum, off equality. -/
theorem sharp_tangent {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x ∈ Ioo 0 π) (hne : x ≠ π/2) :
    2+t*(x-π/2) < (2-t*cos x)/sin x := by
  have hz : tangentGap t (π/2) = 0 := by simp [tangentGap]
  apply sub_pos.mp
  change 0 < tangentGap t x
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨y,hy,hs⟩ := secant (t := t) hx.1 h (half_lt_self pi_pos)
    have cy : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [hx.1,hy.1,pi_pos],hy.2⟩
    have sy := sin_pos_of_pos_of_lt_pi (hx.1.trans hy.1) (hy.2.trans (half_lt_self pi_pos))
    have hn : t*cos y^2-2*cos y < 0 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg (cos y)), cos_le_one y]
    have hq := div_neg_of_neg_of_pos hn (pow_pos sy 2)
    rw [hs, div_lt_iff₀ (sub_pos.mpr h)] at hq
    linarith
  · obtain ⟨y,hy,hs⟩ := secant (t := t) pi_div_two_pos h hx.2
    have cy := cos_neg_of_pi_div_two_lt_of_lt hy.1 (by linarith [hy.2,hx.2,pi_pos])
    have sy := sin_pos_of_pos_of_lt_pi (pi_div_two_pos.trans hy.1) (hy.2.trans hx.2)
    have hn : 0 < t*cos y^2-2*cos y := by nlinarith [mul_nonneg ht (sq_nonneg (cos y))]
    have hq := div_pos hn (pow_pos sy 2)
    rw [hs, div_pos_iff_of_pos_right (sub_pos.mpr h)] at hq
    linarith

theorem small_angle_margin {u t p : ℝ} (hp : 1/4 < p*(1-t)) :
    t*u < u^2 + (1-t)*(p-u) := by nlinarith [sq_nonneg (u-1/2)]

/-- Units are 60 degrees. In the interior take j=0, and count outer gaps otherwise. -/
theorem angle_count {j m : ℕ} (h : 2*m + 6*j ≤ 13)
    (h' : j = 0 → 11 ≤ 2*m) :
    (j = 0 → m = 6) ∧ (1 ≤ j → m ≤ 3) ∧ (2 ≤ j → m = 0) := by omega

end GroemerDisks

-- GroemerDisks.Angles
noncomputable section
namespace GroemerDisks

set_option maxHeartbeats 1500000
open Real Set

def β : ℝ := 6*(2-√3)/π
def q : ℝ := 2-β

theorem rt3_sq : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
theorem rt3_bounds : (1.732 : ℝ) < √3 ∧ (√3 : ℝ) < 1.733 := by
  constructor <;> nlinarith [rt3_sq, Real.sqrt_nonneg (3:ℝ)]
theorem beta_pi : β * π = 6*(2-√3) := div_mul_cancel₀ _ pi_pos.ne'
theorem beta_bounds : 0.5 < β ∧ β < 0.52 := by
  unfold β
  rw [lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
  constructor <;> linarith [pi_gt_d2, pi_lt_d2, rt3_bounds.1, rt3_bounds.2]
theorem q_bounds : 1 < q ∧ q < 2 := by
  unfold q
  constructor <;> linarith [beta_bounds.1, beta_bounds.2]

theorem chord_strict {x : ℝ} (hx : π/3 < x) (hu : x < π/2) :
    √3 + β*(x-π/3) < 2*sin x := by
  have hp := pi_pos
  have h := strictConcaveOn_sin_Icc.secant_strict_mono
    (a := π/3) (x := x) (y := π/2) ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩ hx.ne' (by linarith) hu
  rw [sin_pi_div_two, sin_pi_div_three,
    show (1-√3/2)/(π/2-π/3) = β/2 from (div_eq_iff (by linarith : π/2-π/3 ≠ 0)).2
      (by linarith [beta_pi]), lt_div_iff₀ (sub_pos.mpr hx)] at h
  linarith

theorem chord {x : ℝ} (hx : π/3 ≤ x) (hu : x < π/2) :
    √3 + β*(x-π/3) ≤ 2*sin x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, sin_pi_div_three]
    linarith
  exact (chord_strict h hu).le

theorem half_chord {u : ℝ} (hu : 0 < u) (hu' : u < π/3) :
    0.95 * u ≤ 2*sin (u/2) := by
  have h := strictConcaveOn_sin_Icc.secant_strict_mono (a := 0) (x := u/2) (y := π/6)
    ⟨le_rfl,pi_pos.le⟩ ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    (by linarith) (by linarith) (by linarith)
  rw [sin_zero, sin_pi_div_six, sub_zero, sub_zero, sub_zero, sub_zero] at h
  have hr : (0.95:ℝ) < (1/2)/(π/6) := (lt_div_iff₀ (by linarith)).2 (by linarith [pi_lt_d2])
  have := (lt_div_iff₀ (by linarith : 0 < u/2)).mp (hr.trans h)
  linarith

/-- Smallest angle control, using a chord instead of integrating the derivative. -/
theorem small_control {z : ℝ} (hz : 0 < z) (hz' : z < π/3) :
    √3 + (π/3-z)^2 ≤ (2-cos z)/sin z := by
  have hp := pi_pos
  have hs := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have hl := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ z) (by linarith) hz'.le
  rw [sin_pi_div_three] at hl
  have hm : sin z ≤ 0.95^2 := by linarith [rt3_bounds.2]
  have hc := half_chord (u := π/3-z) (by linarith) (by linarith)
  have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 0.95*(π/3-z)) hc 2
  have ht := sin_sq_eq_half_sub ((π/3-z)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), cos_sub, sin_pi_div_three, cos_pi_div_three] at ht
  rw [le_div_iff₀ hs]
  linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (π/3-z))]

theorem cot_pair {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x+y+z=π) :
    cot y + cot z = sin x / (sin y * sin z) := by
  have sy := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have sz := sin_pos_of_pos_of_lt_pi hz (by linarith)
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, ← sin_pi_sub x,
    show π-x=y+z by linarith, sin_add]
  field_simp
  ring

/-- Multiply by sin x to avoid half-angle denominators. -/
theorem cot_lower {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x+y+z=π) (t : ℝ) :
    (2-t*cos x)/sin x ≤ (2-t)*cot x + cot y + cot z := by
  have sx := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have sz := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have hl : 2*sin y*sin z ≤ 1+cos x := by
    have hc := cos_le_one (y-z)
    rw [cos_sub] at hc
    have hh := cos_pi_sub x
    rw [show π-x=y+z by linarith,cos_add] at hh
    linarith
  rw [add_assoc,cot_pair hx hy hz hs,cot_eq_cos_div_sin,div_le_iff₀ sx,add_mul,
      mul_assoc, div_mul_cancel₀ _ sx.ne']
  rw [← sub_le_iff_le_add', div_mul_eq_mul_div, le_div_iff₀ (mul_pos sy sz)]
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (cos_le_one x)), sin_sq_add_cos_sq x]

theorem cot_ge {x : ℝ} (hx : 0 < x) (hx' : x ≤ π/2) :
    π/2 - x ≤ cot x := by
  have h := le_tan (x := π/2-x) (by linarith) (by linarith)
  rwa [tan_eq_sin_div_cos,sin_pi_div_two_sub,cos_pi_div_two_sub,← cot_eq_cos_div_sin] at h

end GroemerDisks
end

-- GroemerDisks.Face
noncomputable section
namespace GroemerDisks

set_option maxHeartbeats 1500000
open Real Set

/-- Positive angles in decreasing order. The common sine-law multiplier is
the circumdiameter, so all side lengths are recovered from these four numbers. -/
structure Face where
  x : ℝ
  y : ℝ
  z : ℝ
  diam : ℝ
  xy : y ≤ x
  yz : z ≤ y
  hz : 0 < z
  sum : x+y+z = π
  hd : 0 < diam
  short : 2 ≤ diam*sin z

def coeff (a : ℝ) : ℝ := min (a^2/4) q

theorem coeff_ge {a : ℝ} (h : 2 ≤ a) : 1 ≤ coeff a :=
  le_min (by nlinarith) q_bounds.1.le

theorem coeff_strict {a : ℝ} (h : 2 < a) : 1 < coeff a :=
  lt_min (by nlinarith) q_bounds.1

theorem coeff_two : coeff 2 = 1 := by
  unfold coeff
  rw [min_eq_left (by linarith [q_bounds.1])]
  norm_num

namespace Face
variable (f : Face)

def a : ℝ := f.diam*sin f.x
def b : ℝ := f.diam*sin f.y
def c : ℝ := f.diam*sin f.z
def area : ℝ := f.b*f.c/2*sin f.x
def Q : ℝ := coeff f.a*cot f.x + coeff f.b*cot f.y + coeff f.c*cot f.z
def dev : ℝ := max (f.x-π/3) (π/3-f.z)

theorem ypos : 0 < f.y := f.hz.trans_le f.yz
theorem xpos : 0 < f.x := f.ypos.trans_le f.xy
theorem xpi : f.x < π := by linarith [f.sum,f.ypos,f.hz]
theorem xbig : π/3 ≤ f.x := by linarith [f.sum,f.xy,f.yz]
theorem yacute : f.y < π/2 := by linarith [f.sum,f.xy,f.hz]
theorem zsmall : f.z ≤ π/3 := by linarith [f.sum,f.xy,f.yz]
theorem sx : 0 < sin f.x := sin_pos_of_pos_of_lt_pi f.xpos f.xpi
theorem sy : 0 < sin f.y := sin_pos_of_pos_of_lt_pi f.ypos (f.xy.trans_lt f.xpi)
theorem sz : 0 < sin f.z := sin_pos_of_pos_of_lt_pi f.hz (f.yz.trans_lt (f.xy.trans_lt f.xpi))
theorem cy : 0 < cot f.y := by linarith [cot_ge f.ypos f.yacute.le, f.yacute]
theorem cz : 0 < cot f.z := by
  have h := f.yz.trans_lt f.yacute
  linarith [cot_ge f.hz h.le]
theorem sxy : sin f.y ≤ sin f.x := by
  by_cases h : f.x ≤ π/2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [f.ypos,pi_pos]) h f.xy
  rw [← sin_pi_sub f.x]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [f.ypos,pi_pos]) (by linarith)
    (by linarith [f.sum,f.hz])
theorem syz : sin f.z ≤ sin f.y :=
  sin_le_sin_of_le_of_le_pi_div_two (by linarith [f.hz,pi_pos]) f.yacute.le f.yz
theorem ba : f.b ≤ f.a := mul_le_mul_of_nonneg_left f.sxy f.hd.le
theorem cb : f.c ≤ f.b := mul_le_mul_of_nonneg_left f.syz f.hd.le
theorem c2 : 2 ≤ f.c := f.short
theorem b2 : 2 ≤ f.b := f.c2.trans f.cb
theorem a2 : 2 ≤ f.a := f.b2.trans f.ba

theorem coslaw : f.a^2 = f.b^2 + f.c^2 - 2*f.b*f.c*cos f.x := by
  unfold a b c
  rw [show f.x=π-(f.y+f.z) by linarith [f.sum],sin_pi_sub,cos_pi_sub,sin_add,cos_add]
  linear_combination f.diam^2 * sin f.z^2 * sin_sq_add_cos_sq f.y +
    f.diam^2 * sin f.y^2 * sin_sq_add_cos_sq f.z

theorem acute (h : f.a^2/4 < q) : f.x < π/2 := by
  by_contra! he
  have hn := cos_nonpos_of_pi_div_two_le_of_le he (by linarith [f.xpi,pi_pos])
  have hk := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2*f.b*f.c from mul_nonneg (by linarith [f.b2]) (by linarith [f.c2])) hn
  nlinarith [f.coslaw, f.c2, f.b2,q_bounds.2]

private theorem summand {u : ℝ} (hu : 0 < sin u) (d : ℝ) :
    (d*sin u)^2/4*cot u = d^2/4*(sin u*cos u) := by
  rw [cot_eq_cos_div_sin]
  field_simp

theorem uncapped_area :
    f.a^2/4*cot f.x + f.b^2/4*cot f.y + f.c^2/4*cot f.z = f.area := by
  have ht : sin f.x*cos f.x+sin f.y*cos f.y+sin f.z*cos f.z =
      2*sin f.x*sin f.y*sin f.z := by
    rw [show f.x=π-(f.y+f.z) by linarith [f.sum],sin_pi_sub,cos_pi_sub,sin_add,cos_add]
    linear_combination -(sin f.z*cos f.z) * sin_sq_add_cos_sq f.y -
      (sin f.y*cos f.y)*sin_sq_add_cos_sq f.z
  unfold area a b c
  rw [summand f.sx, summand f.sy, summand f.sz]
  linear_combination f.diam^2/4 * ht

theorem uncapped (h : f.a^2/4 < q) : f.Q = f.area := by
  have hb : f.b^2/4 < q := by nlinarith [f.ba,f.b2]
  have hc : f.c^2/4 < q := by nlinarith [f.cb,f.c2]
  unfold Q coeff
  rw [min_eq_left h.le,min_eq_left hb.le,min_eq_left hc.le,f.uncapped_area]

theorem dev_eq :
    f.dev = max |f.x-π/3| (max |f.y-π/3| |f.z-π/3|) := by
  apply le_antisymm
  · refine max_le (le_trans (le_abs_self _) (le_max_left ..)) ?_
    exact le_trans (by linarith [neg_le_abs (f.z-π/3)] : π/3-f.z ≤ |f.z-π/3|)
      ((le_max_right ..).trans (le_max_right ..))
  · have hh : f.x-π/3 ≤ f.dev := le_max_left _ _
    have hl : π/3-f.z ≤ f.dev := le_max_right _ _
    apply max_le
    · rw [abs_le]; constructor <;> linarith [f.xy,f.yz]
    apply max_le <;> rw [abs_le] <;> constructor <;> linarith [f.xy,f.yz]

end Face
end GroemerDisks
end

-- GroemerDisks.Triangle
noncomputable section
namespace GroemerDisks

set_option maxHeartbeats 1500000
open Real Set

namespace Face
variable (f : Face)

def Equi : Prop := f.x = π/3 ∧ f.y = π/3 ∧ f.z = π/3 ∧ f.a = 2 ∧ f.b = 2 ∧ f.c = 2
def RightIso : Prop := f.x = π/2 ∧ f.y = π/4 ∧ f.z = π/4 ∧ f.a^2 = 8 ∧ f.b = 2 ∧ f.c = 2

private theorem gain {a u : ℝ} (ha : 2 ≤ a) (hu : 0 < cot u) :
    cot u ≤ coeff a * cot u := le_mul_of_one_le_left hu.le (coeff_ge ha)

private theorem tight {a u : ℝ} (ha : 2 ≤ a) (hu : 0 < cot u)
    (ht : coeff a * cot u ≤ cot u) : a = 2 := by
  by_contra h
  exact (not_lt.mpr ht) (lt_mul_of_one_lt_left hu (coeff_strict (lt_of_le_of_ne ha (Ne.symm h))))

theorem capped_large (ha : q ≤ f.a^2/4) :
    √3+β*(f.x-π/3) ≤ f.Q ∧ (f.Q ≤ √3+β*(f.x-π/3) → f.RightIso) := by
  have cx : coeff f.a = q := min_eq_right ha
  have hp := cot_lower f.xpos f.ypos f.hz f.sum β
  have hby := gain f.b2 f.cy
  have hcz := gain f.c2 f.cz
  change _ ≤ q*cot f.x + _ + _ at hp
  have hQ : f.Q = q*cot f.x + coeff f.b*cot f.y + coeff f.c*cot f.z := by rw [Q,cx]
  have ht : √3+β*(f.x-π/3) = 2+β*(f.x-π/2) := by linarith [beta_pi]
  by_cases he : f.x = π/2
  · have hl : √3+β*(f.x-π/3) = (2-β*cos f.x)/sin f.x := by rw [ht,he]; simp
    constructor
    · linarith
    intro hu
    have hb := tight f.b2 f.cy (by linarith)
    have hc := tight f.c2 f.cz (by linarith)
    have hyz : f.y = f.z := by
      by_contra h
      have hl' := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [f.hz,pi_pos])
        f.yacute.le (lt_of_le_of_ne f.yz (Ne.symm h))
      have : f.c < f.b := mul_lt_mul_of_pos_left hl' f.hd
      linarith
    have hcos := f.coslaw
    rw [he,cos_pi_div_two,hb,hc] at hcos
    exact ⟨he,by linarith [f.sum],by linarith [f.sum],by linarith,hb,hc⟩
  have ht' := sharp_tangent (t := β) (by linarith [beta_bounds.1])
    (by linarith [beta_bounds.2]) ⟨f.xpos,f.xpi⟩ he
  exact ⟨by linarith,fun h => by exfalso; linarith⟩

theorem capped_small (ha : q ≤ f.a^2/4) (hz : f.x-π/3 < π/3-f.z) :
    √3 + β*(π/3-f.z) < f.Q := by
  have hp := pi_pos
  have hβ : 0 < 1-β := by linarith [beta_bounds.2]
  have cx : coeff f.a = q := min_eq_right ha
  have hy : π/3 < f.y := by linarith [f.sum]
  have hl := small_control f.hz (by linarith [f.xbig])
  have h0 := cot_lower f.hz f.xpos f.ypos (by linarith [f.sum]) 1
  rw [one_mul] at h0
  have ht := small_angle_margin (u := π/3-f.z) (t := β) (p := π/6)
    (by linarith [pi_gt_d2,beta_pi,rt3_bounds.1])
  have hQ : f.Q = (2-β)*cot f.x + coeff f.b*cot f.y + coeff f.c*cot f.z := by rw [Q,cx,q]
  have hcz := gain f.c2 f.cz
  by_cases h : f.x ≤ π/2
  · have hd : π/6 - (π/3-f.z) ≤ cot f.x := by linarith [cot_ge f.xpos h]
    linarith [gain f.b2 f.cy, mul_le_mul_of_nonneg_left hd hβ.le]
  have hzs : sin f.z ≤ 1/2 := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [f.hz]) (by linarith) (by linarith)
  have hys : √3/2 ≤ sin f.y := by
    rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) f.yacute.le hy.le
  have hr : 4 ≤ f.diam := by linarith [mul_le_mul_of_nonneg_left hzs f.hd.le, f.short]
  have hb : 3 ≤ f.b := by
    unfold b
    linarith [mul_le_mul_of_nonneg_right hr f.sy.le,rt3_bounds.1]
  have cb : coeff f.b = 2-β := min_eq_right (show q ≤ f.b^2/4 by nlinarith [q_bounds.2])
  rw [cb] at hQ
  have hd : π/6-(π/3-f.z) ≤ cot f.x + cot f.y := by
    rw [cot_pair f.hz f.xpos f.ypos (by linarith [f.sum])]
    exact le_trans (by linarith : _ ≤ (0:ℝ)) (div_pos f.sz (mul_pos f.sx f.sy)).le
  linarith [mul_le_mul_of_nonneg_left hd hβ.le]

theorem acute_large (ha : f.a^2/4 < q) :
    √3+β*(f.x-π/3) ≤ f.Q ∧ (f.Q ≤ √3+β*(f.x-π/3) → f.Equi) := by
  have hc : 2*sin f.x ≤ f.Q := by
    rw [f.uncapped ha,area]
    exact mul_le_mul_of_nonneg_right (by nlinarith [f.b2,f.c2]) f.sx.le
  refine ⟨(chord f.xbig (f.acute ha)).trans hc, ?_⟩
  intro ht
  have hx : f.x=π/3 := by
    by_contra h
    linarith [chord_strict (lt_of_le_of_ne f.xbig (Ne.symm h)) (f.acute ha)]
  have hy : f.y=π/3 := by linarith [f.sum,f.xy,f.yz]
  have hz : f.z=π/3 := by linarith [f.sum]
  have hc' : f.c=2 := by
    by_contra h
    have hc2 := lt_of_le_of_ne f.c2 (Ne.symm h)
    have hq : 2*sin f.x < f.Q := by
      rw [f.uncapped ha,area]
      exact mul_lt_mul_of_pos_right (by nlinarith [f.b2]) f.sx
    linarith [chord f.xbig (f.acute ha)]
  unfold c at hc'
  rw [hz] at hc'
  exact ⟨hx,hy,hz,by rw [a,hx,hc'],by rw [b,hy,hc'],by rw [c,hz,hc']⟩

/-- Pay the small angle deviation as the sum of the other two increments. -/
theorem acute_small (ha : f.a^2/4 < q) (hz : f.x-π/3 < π/3-f.z) :
    √3+β*(π/3-f.z) < f.Q := by
  have hy : π/3 < f.y := by linarith [f.sum]
  have hx := hy.trans_le f.xy
  have hh := chord_strict hx (f.acute ha)
  have hh' := chord_strict hy f.yacute
  have hsz : sin f.z ≤ √3/2 := by
    rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos,f.hz])
      (by linarith [pi_pos]) f.zsmall
  have hD : 2 ≤ f.diam*sin f.x := f.a2
  have hl := mul_le_mul_of_nonneg_left f.syz f.hd.le
  have hp : 2*(sin f.y-sin f.z) ≤ f.Q - 2*sin f.x := by
    rw [f.uncapped ha,area]
    have h1 : 2*f.b ≤ f.b*f.c := by nlinarith [f.c2,f.b2]
    have h2 := mul_le_mul_of_nonneg_right h1 f.sx.le
    have h3 := mul_le_mul_of_nonneg_right hD (sub_nonneg.mpr f.syz)
    unfold b at h2 ⊢
    linarith [mul_le_mul_of_nonneg_right f.short f.sx.le]
  linarith [congrArg (β * ·) f.sum]

theorem local_bound :
    √3 + β*f.dev ≤ f.Q ∧ (f.Q ≤ √3 + β*f.dev → f.Equi ∨ f.RightIso) := by
  rcases le_total (π/3-f.z) (f.x-π/3) with h|h
  · rw [dev,max_eq_left h]
    rcases lt_or_ge (f.a^2/4) q with ha|ha
    · exact ⟨(f.acute_large ha).1,fun he => .inl ((f.acute_large ha).2 he)⟩
    exact ⟨(f.capped_large ha).1,fun he => .inr ((f.capped_large ha).2 he)⟩
  rw [dev,max_eq_right h]
  rcases h.eq_or_lt with e|hh
  · rw [← e]
    rcases lt_or_ge (f.a^2/4) q with ha|ha
    · exact ⟨(f.acute_large ha).1,fun he => .inl ((f.acute_large ha).2 he)⟩
    exact ⟨(f.capped_large ha).1,fun he => .inr ((f.capped_large ha).2 he)⟩
  have hq : √3 + β*(π/3-f.z) < f.Q := by
    rcases lt_or_ge (f.a^2/4) q with ha|ha
    · exact f.acute_small ha hh
    exact f.capped_small ha hh
  exact ⟨hq.le, fun he => False.elim (hq.not_ge he)⟩


theorem equality_iff : f.Q = √3 + β*f.dev ↔ f.Equi ∨ f.RightIso := by
  refine ⟨fun h => f.local_bound.2 h.le, ?_⟩
  rintro (⟨hx,hy,hz,ha,hb,hc⟩|⟨hx,hy,hz,_,hb,hc⟩)
  · rw [f.uncapped (by rw [ha]; linarith [q_bounds.1]),area,dev,hx,hz,hb,hc,
      sin_pi_div_three]
    simp only [sub_self, max_self]
    ring
  · have ht : cot (π/4) = 1 := by
      rw [cot_eq_cos_div_sin,cos_pi_div_four,sin_pi_div_four,div_self]
      positivity
    have hv : cot (π/2) = 0 := by simp [cot_eq_cos_div_sin]
    rw [Q,dev,hx,hy,hz,hb,hc,ht,hv,coeff_two,max_eq_left (by linarith [pi_pos])]
    linarith [beta_pi]

/-- Lemma 2, with the maximum written out and both equality directions. -/
theorem triangle_lemma :
    let err := max |f.x-π/3| (max |f.y-π/3| |f.z-π/3|)
    √3 + β*err ≤ f.Q ∧ (f.Q = √3 + β*err ↔ f.Equi ∨ f.RightIso) := by
  dsimp only
  rw [← f.dev_eq]
  exact ⟨f.local_bound.1,f.equality_iff⟩

end Face
end GroemerDisks
end

-- GroemerDisks.Incidence
noncomputable section
namespace GroemerDisks

set_option maxHeartbeats 1500000
open Real Set

/-! Incidence certificates. A side stores its length and opposite angle.
A permutation checks that each of the three side occurrences of every face
is used once in the edge grouping. Bridges have no face occurrences. -/

abbrev Side := ℝ × ℝ
def loss (p : Side) := (p.1^2/4 - coeff p.1) * cot p.2
def Face.sides (f : Face) : List Side := [(f.a,f.x),(f.b,f.y),(f.c,f.z)]
def areaSum (fs : List Face) := (fs.map Face.area).sum
def errSum (fs : List Face) := (fs.map Face.dev).sum

inductive EdgeGroups : List Side → Prop
  | empty : EdgeGroups []
  | border {l x : ℝ} {ps} : 0 < x → x ≤ π/2 → EdgeGroups ps → EdgeGroups ((l,x)::ps)
  | inner {l x y : ℝ} {ps} : 0 < x → 0 < y → x+y ≤ π →
      EdgeGroups ps → EdgeGroups ((l,x)::(l,y)::ps)

def Paired (fs : List Face) : Prop := ∃ ps, EdgeGroups ps ∧ (fs.flatMap Face.sides).Perm ps

theorem paired_cot {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x+y ≤ π) :
    0 ≤ cot x + cot y := by
  have sx := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy := sin_pos_of_pos_of_lt_pi hy (by linarith)
  rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,div_add_div _ _ sx.ne' sy.ne']
  apply div_nonneg _ (mul_pos sx sy).le
  have ht := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ x+y) h
  rw [sin_add] at ht
  linarith

theorem total_loss {ps : List Side} (h : EdgeGroups ps) : 0 ≤ (ps.map loss).sum := by
  have hh (a : ℝ) : 0 ≤ a^2/4 - coeff a := sub_nonneg.mpr (min_le_left ..)
  induction h with
  | empty => simp
  | @border l x ps hx h _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (mul_nonneg (hh _) (by linarith [cot_ge hx h])) ih
  | @inner l x y ps hx hy h _ ih =>
    simp only [List.map_cons, List.sum_cons, loss, ← add_assoc, ← mul_add]
    exact add_nonneg (mul_nonneg (hh _) (paired_cot hx hy h)) ih

theorem grouped_area {fs : List Face} (h : Paired fs) :
    (fs.length : ℝ)*√3 + β * errSum fs ≤ areaSum fs := by
  obtain ⟨ps,hp,hm⟩ := h
  have hl := total_loss hp
  rw [← (hm.map loss).sum_eq] at hl
  suffices hs : (fs.length : ℝ)*√3 + β*errSum fs + ((fs.flatMap Face.sides).map loss).sum
      ≤ areaSum fs by linarith
  clear hp hl hm ps
  induction fs with
  | nil => simp [errSum,areaSum]
  | cons f fs ih =>
    have hg : (f.sides.map loss).sum = f.area - f.Q := by
      simp only [Face.sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,loss,Face.Q]
      linarith [f.uncapped_area]
    unfold errSum areaSum at *
    simp only [List.flatMap_cons,List.map_append,List.sum_append,hg,List.length_cons,
      List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith [f.local_bound.1]

/-- Flags select the interior corners of a triangle removed in a peeling.
The rule allows all eight masks, including the zero-cost constant masks. -/
structure Mark where
  f : Face
  p : Bool
  q : Bool
  r : Bool

def Mark.ang (u : Mark) := (if u.p then u.f.x else 0) +
    (if u.q then u.f.y else 0) + (if u.r then u.f.z else 0)
def Mark.count (u : Mark) : ℕ := u.p.toNat + u.q.toNat + u.r.toNat

theorem marked (u : Mark) : |u.ang - u.count * (π/3)| ≤ u.f.dev := by
  rcases u with ⟨f,p,q,r⟩
  have hu : f.x-π/3 ≤ f.dev := le_max_left _ _
  have hl : π/3-f.z ≤ f.dev := le_max_right _ _
  have hs := f.sum
  have hxy := f.xy
  have hyz := f.yz
  cases p <;> cases q <;> cases r <;> norm_num [Mark.ang,Mark.count,abs_le] <;>
    (try constructor) <;> linarith

def turns (ms : List Mark) := (ms.map Mark.ang).sum
def degree (ms : List Mark) := (ms.map Mark.count).sum

theorem layer_error (ms : List Mark) :
    |turns ms - degree ms * (π/3)| ≤ errSum (ms.map Mark.f) := by
  induction ms with
  | nil => simp [turns,degree,errSum]
  | cons u ms ih =>
    have hh := abs_add_le (u.ang-u.count*(π/3)) (turns ms-degree ms*(π/3))
    have hu := marked u
    unfold turns degree errSum at *
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [show u.ang + (List.map Mark.ang ms).sum -
        (↑u.count + ↑(List.map Mark.count ms).sum)*(π/3) =
        u.ang-u.count*(π/3) + ((List.map Mark.ang ms).sum-↑(List.map Mark.count ms).sum*(π/3))
        by ring]
    exact hh.trans (add_le_add hu ih)

def posCurv (m t : ℕ) (ms : List Mark) := 6*m - (3*t + degree ms)

/-- Join child components with three virtual boundary steps per extra component.
Interior vertices supply a full turn. Each still enclosed triangle supplies π.
The last inequality follows from the plane graph edge counts in Lemma 4. -/
inductive Peels : ℕ → ℕ → ℕ → List Face → Prop
  | point : Peels 1 0 0 []
  | outside {s b : ℕ} {fs} : s ≤ b → Peels s b 0 fs
  | join {n m b c r t : ℕ} {fs gs} : Peels n b r fs → Peels m c t gs →
      Peels (n+m) (b+c+3) (r+t) (fs++gs)
  | peel {m c r s b : ℕ} {gs} (ms : List Mark) : Peels m c r gs → s ≤ b →
      turns ms + (gs.length : ℝ)*π = 2*π*m → c+6 ≤ b+posCurv m gs.length ms →
      Peels (s+m) b (posCurv m gs.length ms+r) (ms.map Mark.f++gs)

theorem err_nonneg (fs : List Face) : 0 ≤ errSum fs := by
  induction fs with
  | nil => simp [errSum]
  | cons f fs ih =>
    unfold errSum at *
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg ((sub_nonneg.mpr f.xbig).trans (le_max_left ..)) ih

theorem peel_bounds {n b r : ℕ} {fs} (h : Peels n b r fs) :
    Layers n b r ∧ (r : ℝ)*(π/3) ≤ errSum fs := by
  induction h with
  | point => exact ⟨.point, by simp [errSum]⟩
  | outside h => exact ⟨.outside _ _ h,by simpa using err_nonneg _⟩
  | join _ _ ih jh =>
    refine ⟨.join ih.1 jh.1, ?_⟩
    rw [Nat.cast_add,add_mul,errSum,List.map_append,List.sum_append]
    exact add_le_add ih.2 jh.2
  | @peel m c r s b gs ms _ hs ht hp ih =>
    refine ⟨.peel ih.1 hs hp,?_⟩
    rw [Nat.cast_add,add_mul,errSum,List.map_append,List.sum_append]
    apply add_le_add _ ih.2
    change ↑(posCurv m gs.length ms)*(π/3) ≤ errSum (ms.map Mark.f)
    unfold posCurv
    rcases le_total (3*gs.length+degree ms) (6*m) with h|h
    · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
      norm_num
      linarith [(le_abs_self _).trans (layer_error ms)]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_mul]
    exact err_nonneg _

/-- Area and sharp count bound from a trimmed incidence certificate. -/
theorem mesh_bound {n b r : ℕ} {fs : List Face} (h : Peels n b r fs)
    (pairing : Paired fs) (euler : fs.length + b + 2 = 2*n) :
    12*n ≤ (b+r+3)^2+3 ∧
    2*√3*(n-1:ℝ)+(2-√3)*((b:ℝ)+2*r) ≤ areaSum fs + 2*b := by
  obtain ⟨h1,h2⟩ := peel_bounds h
  refine ⟨isoperimetric h1,?_⟩
  have he : (fs.length : ℝ)+b+2 = 2*n := by exact_mod_cast euler
  have ht := mul_le_mul_of_nonneg_left h2 (by linarith [beta_bounds.1] : 0 ≤ β)
  linarith [grouped_area pairing, congrArg (fun x => x * (r:ℝ)) beta_pi,
    congrArg (fun x => x * √3) he]

end GroemerDisks
end

-- GroemerDisks.Phase
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Angles in the rounding procedure are measured in sixths of a turn.
A band is harmless at shift t when its endpoints round to the same integer. -/
structure Band where
  lo : ℝ
  hi : ℝ
  ord : lo ≤ hi

def Band.width (b : Band) := b.hi-b.lo
def Band.free (b : Band) (t : ℝ) := ⌊b.lo+t⌋ = ⌊b.hi+t⌋
def Band.hits (b : Band) (t : ℝ) := ⌊b.hi+t⌋-⌊b.lo+t⌋

def width (bs : List Band) := (bs.map Band.width).sum
def hits (bs : List Band) (t : ℝ) := (bs.map (fun b => b.hits t)).sum
def Free (bs : List Band) (t : ℝ) := ∀ b ∈ bs, Band.free b t

theorem hits_zero {bs : List Band} {t : ℝ} : 0 ≤ hits bs t ∧
    (hits bs t ≤ 0 → Free bs t) := by
  induction bs with
  | nil => simp [hits,Free]
  | cons b bs ih =>
    have hb : 0 ≤ b.hits t :=
      sub_nonneg.mpr (Int.floor_mono (add_le_add_left b.ord t))
    rw [show hits (b::bs) t=b.hits t+hits bs t by simp [hits]]
    refine ⟨add_nonneg hb ih.1, ?_⟩
    intro hn c hc
    rcases List.mem_cons.mp hc with rfl|h
    · unfold Band.free
      unfold Band.hits at *
      omega
    exact ih.2 (by linarith) c h

theorem grid_bound (bs : List Band) (n : ℕ) :
    ((∑ i ∈ Finset.range n, hits bs ((i:ℝ)/n) : ℤ) : ℝ) ≤ n * width bs + bs.length := by
  induction bs with
  | nil => simp [hits,width]
  | cons b bs ih =>
    have h (v : ℝ) : hits (b::bs) v = (⌊b.hi+v⌋-⌊b.lo+v⌋)+hits bs v :=
      by simp [hits,Band.hits]
    simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,Int.sum_floor_add_div,
      Int.cast_add,Int.cast_sub,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show width (b::bs) = b.hi-b.lo+width bs by simp [width,Band.width]]
    linarith [Int.floor_le ((n:ℝ)*b.hi),Int.lt_floor_add_one ((n:ℝ)*b.lo)]

theorem grid_below (bs : List Band) (k : ℤ) (hw : width bs < k) :
    ∃ t : ℝ, hits bs t < k := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((bs.length:ℝ)/(k-width bs))
  rw [div_lt_iff₀ (by linarith : 0 < k-width bs)] at hn
  by_contra! he
  have h (i : ℕ) (_ : i ∈ Finset.range n) : k ≤ hits bs ((i:ℝ)/n) := he _
  have hl := Finset.sum_le_sum h
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hl
  have hz : (n:ℝ)*k ≤ ((∑ i ∈ Finset.range n, hits bs ((i:ℝ)/n) : ℤ) : ℝ) :=
    by exact_mod_cast hl
  linarith [grid_bound bs n]

theorem choose_shift (bs : List Band) (hw : width bs < 1) :
    ∃ t : ℝ, Free bs t := by
  obtain ⟨t,ht⟩ := grid_below bs 1 (by simpa using hw)
  exact ⟨t,hits_zero.2 (by omega)⟩

theorem no_width {bs : List Band} (h : width bs ≤ 0) (t : ℝ) : Free bs t := by
  have aux (l : List Band) : 0 ≤ width l := by
    induction l with
    | nil => simp [width]
    | cons b bs ih =>
      rw [show width (b::bs)=b.width+width bs by simp [width]]
      exact add_nonneg (sub_nonneg.mpr b.ord) ih
  induction bs with
  | nil => simp [Free]
  | cons b bs ih =>
    have he : b.width+width bs ≤ 0 := by simpa [width] using h
    have ho := b.ord
    unfold Band.width at he
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hm
    · have heq : c.lo=c.hi := by linarith [aux bs]
      simp [Band.free,heq]
    exact ih (by linarith) c hm

theorem width_append (a b : List Band) : width (a++b) = width a + width b := by
  simp [width]

theorem Free.append {a b : List Band} {t} (h : Free a t) (k : Free b t) :
    Free (a++b) t := by
  intro c hc
  exact (List.mem_append.mp hc).elim (h c) (k c)

theorem Free.shift {bs : List Band} {t : ℝ} (h : Free bs t) (z : ℤ) : Free bs (t-z) := by
  intro b hb
  unfold Band.free
  rw [← add_sub_assoc,← add_sub_assoc,Int.floor_sub_intCast,Int.floor_sub_intCast,h b hb]

theorem Band.free.eq {b : Band} {t u v : ℝ} (h : b.free t)
    (hu : b.lo ≤ u ∧ u ≤ b.hi) (hv : b.lo ≤ v ∧ v ≤ b.hi) :
    ⌊u+t⌋ = ⌊v+t⌋ := by
  have hm (x : ℝ) (hx : b.lo ≤ x ∧ x ≤ b.hi) : ⌊x+t⌋ = ⌊b.hi+t⌋ := by
    exact le_antisymm (Int.floor_mono (by linarith [hx.2]))
      (by rw [← h]; exact Int.floor_mono (by linarith [hx.1]))
  exact (hm _ hu).trans (hm _ hv).symm

def scale : ℝ := 3/π
theorem scale_pos : 0 < scale := div_pos (by norm_num) pi_pos
theorem scale_pi : scale * π = 3 := div_mul_cancel₀ _ pi_pos.ne'
theorem rate : 2*(2-√3)*scale = β := by unfold scale β; ring

structure Ray where
  h : ℝ
  len : ℝ

def index (t : ℝ) (r : Ray) := ⌊r.h+t⌋
def tally (t : ℝ) (w : List Ray) := trace (w.map (index t))
def border (w : List Ray) := (w.map Ray.len).sum

structure Tile where
  f : Face
  h : ℝ
  flip : Bool

namespace Tile
variable (a : Tile)

def u : ℝ := 1-scale*(if a.flip then a.f.y else a.f.z)
def v : ℝ := scale*(if a.flip then a.f.z else a.f.y)-1
def tab : Band :=
  ⟨a.h + min 0 (min a.u a.v), a.h + max 0 (max a.u a.v),
    by linarith [min_le_left (0:ℝ) (min a.u a.v),le_max_left (0:ℝ) (max a.u a.v)]⟩
def word : List Ray :=
  [⟨a.h,a.f.a⟩, ⟨a.h+a.u+2,if a.flip then a.f.c else a.f.b⟩,
    ⟨a.h+a.v+4,if a.flip then a.f.b else a.f.c⟩]

theorem spread : a.tab.width ≤ scale*a.f.dev := by
  have hx : a.f.x-π/3 ≤ a.f.dev := le_max_left _ _
  have hz : π/3-a.f.z ≤ a.f.dev := le_max_right _ _
  have he := mul_le_mul_of_nonneg_left hx scale_pos.le
  have ht := mul_le_mul_of_nonneg_left hz scale_pos.le
  have h1 := mul_le_mul_of_nonneg_left a.f.xy scale_pos.le
  have h2 := mul_le_mul_of_nonneg_left a.f.yz scale_pos.le
  have h3 := congrArg (scale * ·) a.f.sum
  have h4 := scale_pi
  have h5 : 0 ≤ scale*a.f.dev :=
    mul_nonneg scale_pos.le ((sub_nonneg.mpr a.f.xbig).trans hx)
  simp only [Band.width,tab,Tile.u,Tile.v]
  rw [sub_le_iff_le_add]
  simp only [add_min, add_max]
  cases a.flip <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    repeat' first | apply max_le | apply le_min | linarith

theorem equi_zero (he : a.f.Equi) : a.tab.width = 0 := by
  have h := a.spread
  rw [Face.dev,he.1,he.2.2.1,sub_self,max_self,mul_zero] at h
  exact le_antisymm h (sub_nonneg.mpr a.tab.ord)

theorem right_tab (he : a.f.RightIso) :
    a.tab.lo = a.h-1/4 ∧ a.tab.hi = a.h+1/4 := by
  have hu : a.u = 1/4 := by
    unfold u
    rw [he.2.1,he.2.2.1,ite_self]
    linarith [scale_pi]
  have hv : a.v = -1/4 := by
    unfold v
    rw [he.2.1,he.2.2.1,ite_self]
    linarith [scale_pi]
  norm_num [tab,hu,hv]
  ring

theorem unit_loop {t} (h : a.tab.free t) : tally t a.word = loop 1 := by
  have hh : a.tab.lo ≤ a.h ∧ a.h ≤ a.tab.hi := by
    simp [tab]
  have hu : a.tab.lo ≤ a.h+a.u ∧ a.h+a.u ≤ a.tab.hi := by
    simp [tab]
  have hv : a.tab.lo ≤ a.h+a.v ∧ a.h+a.v ≤ a.tab.hi := by
    simp [tab]
  have hu' : ⌊a.h+a.u+2+t⌋=⌊a.h+t⌋+2 := by
    rw [show a.h+a.u+2+t=a.h+a.u+t+2 by ring, Int.floor_add_ofNat, h.eq hu hh]
  have hv' : ⌊a.h+a.v+4+t⌋=⌊a.h+t⌋+4 := by
    rw [show a.h+a.v+4+t=a.h+a.v+t+4 by ring, Int.floor_add_ofNat, h.eq hv hh]
  have he (i : ℤ) : merge (dir i) (loop 0) = dir i := by simp [merge,loop]
  simp only [tally,word,index,List.map_cons,List.map_nil,trace,he,hu',hv']
  exact (dir_corners _).2
end Tile

def tabs (fs : List Tile) := fs.map Tile.tab
def faces (fs : List Tile) := fs.map Tile.f

theorem all_spread (fs : List Tile) :
    width (tabs fs) ≤ scale*errSum (faces fs) := by
  induction fs with
  | nil => simp [tabs,faces,width,errSum]
  | cons a fs ih =>
    simp only [tabs,faces,width,errSum,List.map_cons,List.sum_cons] at ih ⊢
    linarith [a.spread]

end GroemerDisks
end

-- GroemerDisks.Paving
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

def Ray.back (r : Ray) : Ray := ⟨r.h+3,r.len⟩
def Ray.lift (r : Ray) (k : ℤ) : Ray := ⟨r.h+6*k,r.len⟩

/-- Construct the exterior word from triangular faces and bridge traversals.
A complete turn may be added to any heading, by cycling the word. -/
inductive Paved : List Tile → List Ray → Prop
  | empty : Paved [] []
  | pair (a : Ray) (h : 2 ≤ a.len) : Paved [] [a,a.back]
  | cell (f : Tile) : Paved [f] f.word
  | join {fs gs u v} : Paved fs u → Paved gs v → Paved (fs++gs) (u++v)
  | cycle {fs u v} : Paved fs (u++v) → Paved fs (v++u)
  | erase {fs w a} : Paved fs (a::a.back::w) → Paved fs w
  | lift {fs w a} (k : ℤ) : Paved fs (a::w) → Paved fs (a.lift k::w)
  | order {fs gs w} : Paved fs w → fs.Perm gs → Paved gs w

theorem Paved.lengths {fs w} (p : Paved fs w) :
    ∀ a ∈ w, 2 ≤ a.len := by
  induction p with
  | empty => simp
  | pair a h => simp [Ray.back,h]
  | cell f =>
    cases hh : f.flip <;> simp [Tile.word,hh,f.f.a2,f.f.b2,f.f.c2]
  | join _ _ ih jh =>
    intro a ha
    exact (List.mem_append.mp ha).elim (ih a) (jh a)
  | cycle _ ih =>
    intro a ha
    exact ih a (List.mem_append.mpr (List.mem_append.mp ha).symm)
  | erase _ ih => exact fun a ha => ih a (by simp [ha])
  | @lift fs w a k _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact ih a (List.mem_cons_self ..)
    exact ih a (List.mem_cons_of_mem _ h)
  | order _ _ ih => exact ih

theorem border_min {w : List Ray} (h : ∀ a ∈ w, 2 ≤ a.len) :
    2*(w.length:ℝ) ≤ border w ∧ (border w ≤ 2*(w.length:ℝ) → ∀ a ∈ w, a.len=2) := by
  induction w with
  | nil => simp [border]
  | cons a w ih =>
    have ha := h a (List.mem_cons_self ..)
    have hw := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [show border (a::w) = a.len+border w by simp [border],
      List.length_cons,Nat.cast_add,Nat.cast_one]
    refine ⟨by linarith [hw.1],?_⟩
    intro hs b hb
    rcases List.mem_cons.mp hb with rfl|h'
    · linarith [hw.1]
    exact hw.2 (by linarith) b h'

theorem index_back (a : Ray) (t : ℝ) : index t a.back = index t a+3 := by
  simp only [index,Ray.back]
  rw [show a.h+3+t=a.h+t+3 by ring,Int.floor_add_ofNat]

theorem index_lift (a : Ray) (t : ℝ) (k : ℤ) :
    index t (a.lift k) = index t a+6*k := by
  simp only [index,Ray.lift]
  rw [show a.h+6*k+t=a.h+t+↑(6*k:ℤ) by push_cast; ring,Int.floor_add_intCast]

theorem Paved.area {fs w} (p : Paved fs w) {t} (hf : Free (tabs fs) t) :
    tally t w = loop fs.length := by
  induction p with
  | empty => simp [tally,trace]
  | pair a h =>
    have he (i : ℤ) : merge (dir i) (loop 0) = dir i := by simp [merge,loop]
    simp only [tally,List.map_cons,List.map_nil,trace,index_back,he,List.length_nil,Nat.cast_zero]
    exact (dir_corners _).1
  | cell f =>
    simpa using f.unit_loop (t:=t) (hf f.tab (by simp [tabs]))
  | @join fs gs u v _ _ ih jh =>
    have hu := ih (fun b hb => hf b (by simp only [tabs,List.map_append]; exact List.mem_append_left _ hb))
    have hv := jh (fun b hb => hf b (by simp only [tabs,List.map_append]; exact List.mem_append_right _ hb))
    simp only [tally,List.map_append,trace_append,List.length_append,Nat.cast_add] at *
    simp [hu,hv,merge,loop]
  | cycle _ ih =>
    specialize ih hf
    simp only [tally,List.map_append,trace_append] at ih ⊢
    exact loop_rotate ih
  | @erase fs w a _ ih =>
    specialize ih hf
    simp only [tally,List.map_cons,trace,index_back,← merge_assoc,(dir_corners _).1] at ih
    rw [show ∀ w, merge (loop 0) w=w by intro u; simp [merge,loop]] at ih
    exact ih
  | @lift fs w a k _ ih =>
    have hd : dir (index t (a.lift k))=dir (index t a) := by
      apply dir_congr
      rw [index_lift]
      omega
    specialize ih hf
    simp only [tally,List.map_cons,trace,hd] at ih ⊢
    exact ih
  | order _ perm ih =>
    rw [← perm.length_eq]
    exact ih (fun b hb => hf b ((perm.map Tile.tab).mem_iff.mp hb))

/-- Count phase cuts on non-unit edges. Backtracking contributes an even number. -/
def markLong (t : ℝ) (r : Ray) : ℤ :=
  if 2 < r.len then ⌊r.h+1/4+t⌋ - ⌊r.h-1/4+t⌋ else 0

def marks (t : ℝ) (w : List Ray) := (w.map (markLong t)).sum

theorem mark_shift (t : ℝ) (r : Ray) (i : ℤ) :
    markLong t ⟨r.h+i,r.len⟩=markLong t r := by
  unfold markLong
  rw [show r.h+i+1/4+t=r.h+1/4+t+i by ring,
      show r.h+i-1/4+t=r.h-1/4+t+i by ring,
      Int.floor_add_intCast,Int.floor_add_intCast]
  split <;> omega

theorem Tile.marked {f : Tile} (t : ℝ) (he : f.f.Equi ∨ f.f.RightIso) :
    marks t f.word = f.tab.hits t := by
  rcases he with he|he
  · have h : f.tab.hi=f.tab.lo := sub_eq_zero.mp (f.equi_zero he)
    simp [marks,Tile.word,markLong,Band.hits,h,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2]
  · have ha : 2 < f.f.a := by nlinarith [he.2.2.2.1,f.f.a2]
    obtain ⟨hl,hu⟩ := f.right_tab he
    simp [marks,Tile.word,markLong,Band.hits,hu,hl,ha,he.2.2.2.2.1,he.2.2.2.2.2]

theorem Paved.parity {fs w} (p : Paved fs w) (t : ℝ)
    (he : ∀ a ∈ fs, a.f.Equi ∨ a.f.RightIso) :
    marks t w % 2 = hits (tabs fs) t % 2 := by
  induction p with
  | empty => simp [marks,hits,tabs]
  | pair a h =>
    have ha : markLong t a.back = markLong t a := by
      simpa [Ray.back] using mark_shift t a 3
    simp [marks,ha,hits,tabs]
    omega
  | cell f =>
    rw [Tile.marked t (he f (by simp))]
    simp [hits,tabs]
  | join _ _ ih jh =>
    specialize ih (fun a ha => he a (List.mem_append_left _ ha))
    specialize jh (fun a ha => he a (List.mem_append_right _ ha))
    simp only [marks,hits,tabs,List.map_append,List.sum_append] at *
    omega
  | cycle _ ih =>
    simpa [marks,add_comm] using ih he
  | @erase fs w a _ ih =>
    have ha : markLong t a.back = markLong t a := by
      simpa [Ray.back] using mark_shift t a 3
    specialize ih he
    simp only [marks,List.map_cons,List.sum_cons,ha] at ih ⊢
    omega
  | @lift fs w a k _ ih =>
    have ha : markLong t (a.lift k) = markLong t a := by
      simpa [Ray.lift] using mark_shift t a (6*k)
    simpa [marks,ha] using ih he
  | order _ perm ih =>
    simp only [hits,tabs,← ((perm.map Tile.tab).map (fun b => b.hits t)).sum_eq]
    exact ih (fun a ha => he a (perm.mem_iff.mp ha))

end GroemerDisks
end

-- GroemerDisks.Outline
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! A lifted outline begins at the first heading and ends one turn later.
A negative turn costs its absolute size. -/

def turnsFrom (x : ℝ) : List ℝ → List ℝ
  | [] => []
  | y::l => (y-x)::turnsFrom y l

def declines (x : ℝ) : List ℝ → List Band
  | [] => []
  | y::l => ⟨y,max x y, le_max_right _ _⟩::declines y l

def debt (l : List ℝ) := (l.map (fun x => max 0 (-x))).sum

theorem declines_width (x : ℝ) (l : List ℝ) :
    width (declines x l) = debt (turnsFrom x l) := by
  induction l generalizing x with
  | nil => simp [declines,turnsFrom,debt,width]
  | cons y l ih =>
    have he : max x y-y = max 0 (-(y-x)) := by
      rcases le_total x y with h|h
      · rw [max_eq_right h,max_eq_left (by linarith)]; ring
      rw [max_eq_left h,max_eq_right (by linarith)]; ring
    simp only [declines,width,turnsFrom,debt,Band.width,List.map_cons,List.sum_cons,he] at ih ⊢
    rw [ih]

theorem declines_sorted {x t : ℝ} {l : List ℝ} (h : Free (declines x l) t) :
    ((x::l).map (fun y => ⌊y+t⌋)).Pairwise (· ≤ ·) := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    have hx : ⌊x+t⌋ ≤ ⌊y+t⌋ := by
      have hb : ⌊y+t⌋ = ⌊max x y+t⌋ :=
        h ⟨y,max x y,le_max_right _ _⟩ (List.mem_cons_self ..)
      rw [hb]
      exact Int.floor_mono (by linarith [le_max_left x y])
    have hy := ih (x:=y) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,hy⟩
    intro i hi
    rw [List.map_cons] at hi hy
    rcases List.mem_cons.mp hi with rfl|hm
    · exact hx
    exact hx.trans ((List.pairwise_cons.mp hy).1 i hm)

def chain (r : Ray) (w : List Ray) := w.map Ray.h ++ [r.h+6]
def exterior (r : Ray) (w : List Ray) := turnsFrom r.h (chain r w)
def avoid (fs : List Tile) (r : Ray) (w : List Ray) :=
  tabs fs ++ declines r.h (chain r w)

theorem rounded_form {fs : List Tile} {r : Ray} {w : List Ray}
    (p : Paved fs (r::w)) {t : ℝ} (h : Free (avoid fs r w) t) :
    ∃ x y z : ℤ, ((r::w).length:ℤ)^2-6*fs.length=form x y z := by
  let s := t - (⌊r.h+t⌋ : ℝ)
  have hs : Free (avoid fs r w) s := h.shift _
  have h0 : ⌊r.h+s⌋=0 := by
    unfold s
    rw [← add_sub_assoc,Int.floor_sub_intCast,sub_self]
  have h6 : ⌊r.h+6+s⌋=6 := by
    rw [show r.h+6+s=r.h+s+6 by ring,Int.floor_add_ofNat,h0,zero_add]
  have hl := declines_sorted (x:=r.h) (l:=chain r w) (t:=s)
    (fun b hb => hs b (List.mem_append_right _ hb))
  have hw : (r.h::chain r w).map (fun y => ⌊y+s⌋) =
      0::(w.map (index s) ++ [6]) := by
    simp only [chain,List.map_append,List.map_cons,List.map_nil,List.map_map,
      Function.comp_def,h0,h6]
    rfl
  rw [hw,List.pairwise_cons] at hl
  have ht := p.area (t:=s) (fun b hb => hs b (List.mem_append_left _ hb))
  unfold tally at ht
  let u := (r::w).map (index s)
  have hu : u=0::w.map (index s) := by simp [u,index,h0]
  have hg := List.pairwise_append.mp hl.2
  have h1 : u.Pairwise (· ≤ ·) := by
    rw [hu,List.pairwise_cons]
    exact ⟨fun i hi => hl.1 i (List.mem_append_left _ hi),hg.1⟩
  have h2 : ∀ i ∈ u, 0 ≤ i ∧ i ≤ 6 := by
    rw [hu]
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hm
    · decide
    exact ⟨hl.1 i (List.mem_append_left _ hm), hg.2.2 i hm 6 (by simp)⟩
  simpa only [u,List.length_map] using trace_form h1 h2 ht

theorem round_small {fs : List Tile} {r : Ray} {w : List Ray}
    (p : Paved fs (r::w))
    (hs : scale*errSum (faces fs)+debt (exterior r w)<1) :
    ∃ x y z : ℤ, ((r::w).length:ℤ)^2-6*fs.length=form x y z := by
  have h : width (avoid fs r w)<1 := by
    rw [avoid,width_append,declines_width]
    exact lt_of_le_of_lt (add_le_add_left (all_spread fs) _) hs
  obtain ⟨t,ht⟩ := choose_shift _ h
  exact rounded_form p ht

/-- At total error one the crude union bound permits a full covering.
Equilateral and right faces, with length-two boundary, force even multiplicity. -/
theorem round_limit {fs : List Tile} {r : Ray} {w : List Ray}
    (p : Paved fs (r::w)) (hs : scale*errSum (faces fs) ≤ 1)
    (hg : debt (exterior r w) ≤ 0)
    (hb : border (r::w) ≤ 2*((r::w).length:ℝ))
    (he : ∀ a ∈ fs, a.f.Equi ∨ a.f.RightIso) :
    ∃ x y z : ℤ, ((r::w).length:ℤ)^2-6*fs.length=form x y z := by
  obtain ⟨t,ht⟩ := grid_below (tabs fs) 2 (by
    push_cast
    linarith [all_spread fs])
  have hm : marks t (r::w)=0 := by
    have hl := (border_min p.lengths).2 hb
    unfold marks
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    simp [markLong,hl i hi]
  have h := p.parity t he
  rw [hm] at h
  have hf : Free (tabs fs) t := hits_zero.2 (by omega)
  exact rounded_form p (hf.append (no_width (by rw [declines_width]; exact hg) t))

end GroemerDisks
end

-- GroemerDisks.Trim
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Strip an obtuse boundary face. Keep the adjacent edges, including
both occurrences if an edge becomes a bridge. Turns are in units π/3. -/

def Face.stretch (f : Face) := f.b+f.c-f.a

theorem Face.detour (f : Face) (hx : π/2 ≤ f.x) :
    f.stretch ≤ 10/7*(f.area-f.stretch) := by
  have hc := cos_nonpos_of_pi_div_two_le_of_le hx (by linarith [f.xpi,pi_pos])
  have hb : 4 ≤ f.b*f.c := by nlinarith [f.b2,f.c2]
  have hh := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ f.b*f.c) hc
  have ha : 2.8 < f.a := by nlinarith [f.coslaw,f.b2,f.c2,f.a2]
  have hz : 1+cos f.x ≤ sin f.x := by
    by_contra! h
    have hu := mul_pos (sub_pos.mpr h)
      (show 0 < 1+cos f.x+sin f.x by linarith [f.sx])
    nlinarith [sin_sq_add_cos_sq f.x]
  have he : f.stretch ≤ 5/17*(f.b*f.c*sin f.x) := by
    rcases le_total f.stretch 0 with h|h
    · exact h.trans (mul_nonneg (by norm_num) (mul_nonneg (by linarith) f.sx.le))
    have hl := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ f.b*f.c)
    have hm := mul_le_mul_of_nonneg_left (show 6.8 ≤ f.a+f.b+f.c by
      linarith [f.b2,f.c2]) h
    unfold stretch at *
    linarith [f.coslaw]
  unfold area
  linarith

theorem Face.trim_cost (f : Face) (hx : π/2 ≤ f.x) :
    β*(π-f.x) < f.area-f.stretch := by
  have he := f.detour hx
  unfold area at he
  have hb : 4 ≤ f.b*f.c := by nlinarith [f.b2,f.c2]
  have hsin := Real.mul_le_sin (x:=π-f.x) (by linarith [f.xpi]) (by linarith)
  rw [sin_pi_sub] at hsin
  have ht : β < 14/17*(2/π) := by
    unfold β
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right pi_pos]
    linarith [rt3_bounds.1]
  have hh' := mul_lt_mul_of_pos_right ht (sub_pos.mpr f.xpi)
  unfold area
  linarith [mul_le_mul_of_nonneg_right hb f.sx.le]

def stretchSum (fs : List Face) := (fs.map Face.stretch).sum

/-- The two old turns grow by the base angles and the new turn is X - π.
Permutations allow the next pair of adjacent turns to be brought to the front. -/
inductive Cuts : List Face → List ℝ → Prop
  | start (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) : Cuts [] l
  | step {fs x y l} (f : Face) (h : π/2 ≤ f.x) : Cuts fs (x::y::l) →
      Cuts (f::fs) ((x+scale*f.y)::(y+scale*f.z)::(scale*(f.x-π))::l)
  | perm {fs l k} : Cuts fs l → l.Perm k → Cuts fs k

theorem debt_nonneg (l : List ℝ) : 0 ≤ debt l := by
  induction l with
  | nil => simp [debt]
  | cons a l ih =>
    simp only [debt,List.map_cons,List.sum_cons] at *
    exact add_nonneg (le_max_left ..) ih

theorem Cuts.account {fs l} (h : Cuts fs l) :
    2*(2-√3)*debt l ≤ areaSum fs - stretchSum fs ∧
    (areaSum fs - stretchSum fs ≤ 2*(2-√3)*debt l → fs=[]) := by
  induction h with
  | start l h =>
    have hz : debt l = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact max_eq_left (by linarith [h a ha])
    simp [hz,areaSum,stretchSum]
  | @perm fs l k _ hp ih =>
    unfold debt at *
    rw [← (hp.map (fun x => max 0 (-x))).sum_eq]
    exact ih
  | @step fs x y l f hx _ ih =>
    have ht : debt ((x+scale*f.y)::(y+scale*f.z)::(scale*(f.x-π))::l) ≤
        debt (x::y::l)+scale*(π-f.x) := by
      have hd (a b : ℝ) (h : 0 < b) : max 0 (-(a+scale*b)) ≤ max 0 (-a) := by
        exact max_le_max le_rfl (by linarith [mul_pos scale_pos h])
      have hh : max 0 (-(scale*(f.x-π))) = -(scale*(f.x-π)) :=
        max_eq_right (by linarith [mul_pos scale_pos (sub_pos.mpr f.xpi)])
      simp only [debt,List.map_cons,List.sum_cons,hh]
      linarith [hd x f.y f.ypos,hd y f.z f.hz]
    have hh := mul_le_mul_of_nonneg_left ht (by linarith [rt3_bounds.2] :
      0 ≤ 2*(2-√3))
    have hn := f.trim_cost hx
    rw [← rate] at hn
    simp only [areaSum,stretchSum,List.map_cons,List.sum_cons] at ih ⊢
    have h1 := ih.1
    constructor
    · linarith
    intro he
    exfalso
    linarith

theorem Cuts.detour {fs l} (h : Cuts fs l) :
    stretchSum fs ≤ 10/7*(areaSum fs - stretchSum fs) := by
  induction h with
  | start => simp [stretchSum,areaSum]
  | perm _ _ ih => exact ih
  | step f he _ ih =>
    simp only [areaSum,stretchSum,List.map_cons,List.sum_cons] at ih ⊢
    linarith [f.detour he]

theorem face_slack {fs : List Face} (h : Paired fs)
    (ht : areaSum fs ≤ (fs.length:ℝ)*√3 + β * errSum fs) :
    ∀ a ∈ fs, a.Equi ∨ a.RightIso := by
  obtain ⟨ps,hp,hm⟩ := h
  have hl := total_loss hp
  rw [← (hm.map loss).sum_eq] at hl
  let slack (f : Face) := f.Q - (√3+β*f.dev)
  have iden (gs : List Face) :
      (gs.map slack).sum + ((gs.flatMap Face.sides).map loss).sum =
      areaSum gs - ((gs.length:ℝ)*√3+β*errSum gs) := by
    induction gs with
    | nil => simp [areaSum,errSum]
    | cons a gs ih =>
      have hg : (a.sides.map loss).sum = a.area - a.Q := by
        simp only [Face.sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,loss,Face.Q]
        linarith [a.uncapped_area]
      simp only [areaSum,errSum,List.map_cons,List.sum_cons,List.flatMap_cons,
        List.map_append,List.sum_append,hg,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
      dsimp only [slack]
      linarith
  have h0 (gs : List Face) : 0 ≤ (gs.map slack).sum := by
    induction gs with
    | nil => simp
    | cons a gs ih =>
      rw [List.map_cons,List.sum_cons]
      exact add_nonneg (sub_nonneg.mpr a.local_bound.1) ih
  intro a ha
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  have he := iden (u++a::v)
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at he
  apply a.local_bound.2
  have hu := h0 u
  have hv := h0 v
  change (List.map slack u).sum+(a.Q-(√3+β*a.dev)+(List.map slack v).sum)+_=_ at he
  linarith

end GroemerDisks
end

-- GroemerDisks.Certificate
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Certificate form of the disk theorem. A certificate records local
incidence, turn and area data. It does not request any lattice coordinates
or arithmetic condition on the shape from its producer. -/

def alpha : ℝ := 2-√3
theorem alpha_pos : 0 < alpha := sub_pos.mpr (by linarith [rt3_bounds.2])

structure Mesh (n : ℕ) where
  tiles : List Tile
  removed : List Face
  first : Ray
  rest : List Ray
  r : ℕ
  paved : Paved tiles (first::rest)
  cuts : Cuts removed (exterior first rest)
  paired : Paired (faces tiles)
  peels : Peels n (first::rest).length r (faces tiles)
  euler : tiles.length + (first::rest).length + 2 = 2*n

def candidate (n p : ℕ) : ℝ := 2*√3*((n:ℝ)-1)+alpha*p
def Exceptional (n L : ℕ) : Prop :=
  ∃ j m : ℕ, (L+3)^2+3=12*n+9^(j+1)*(3*m+2)

theorem repr_bound {n b t : ℕ} (he : t+b+2=2*n)
    (hr : ∃ x y z : ℤ, (b:ℤ)^2-6*t=form x y z) :
    12*n ≤ cap b ∧ ¬Exceptional n b := by
  obtain ⟨x,y,z,h⟩ := hr
  have he' : (t:ℤ)+b+2=2*n := by exact_mod_cast he
  have hd : ((b:ℤ)+3)^2+3=12*n+form x y z := by linarith
  constructor
  · have ht : 12*(n:ℤ) ≤ ((b:ℤ)+3)^2+3 := by
      rw [hd,form]
      nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    unfold cap
    exact_mod_cast ht
  rintro ⟨j,m,hf⟩
  have hz : ((b:ℤ)+3)^2+3=12*n+9^(j+1)*(3*(m:ℤ)+2) := by exact_mod_cast hf
  exact no_form x y z m (j+1) (by linarith)

theorem floor_bound {n b L : ℕ} (hl : (L+2)^2+3 < 12*n)
    (hb : 12*n ≤ cap b) : L ≤ b := by
  by_contra! h
  have := Nat.pow_le_pow_left (show b+3 ≤ L+2 by omega) 2
  unfold cap at *
  omega

private theorem zero_equi {fs : List Face} (hz : errSum fs ≤ 0)
    (he : ∀ a ∈ fs, a.Equi ∨ a.RightIso) : ∀ a ∈ fs, a.Equi := by
  intro a ha
  rcases he a ha with h|h
  · exact h
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  rw [show errSum (u++a::v)=errSum u+(a.dev+errSum v) by simp [errSum]] at hz
  have h1 : a.x-π/3 ≤ a.dev := le_max_left _ _
  linarith [err_nonneg u,err_nonneg v,pi_pos,h.1]

private theorem equi_sum {fs : List Face} (he : ∀ a ∈ fs, a.Equi) :
    areaSum fs=(fs.length:ℝ)*√3 := by
  induction fs with
  | nil => simp [areaSum]
  | cons a fs ih =>
    have ht := he a (List.mem_cons_self ..)
    have ha : a.area=√3 := by
      rw [Face.area,ht.1,ht.2.2.2.2.1,ht.2.2.2.2.2,sin_pi_div_three]
      ring
    specialize ih (fun b hb => he b (List.mem_cons_of_mem _ hb))
    simp only [areaSum,List.map_cons,List.sum_cons,ha,List.length_cons,Nat.cast_add,
      Nat.cast_one] at ih ⊢
    linarith

namespace Mesh
variable {n : ℕ} (m : Mesh n)

def b : ℕ := (m.first::m.rest).length
def outline : ℝ := border (m.first::m.rest)
def A : ℝ := areaSum (faces m.tiles) + areaSum m.removed
def P : ℝ := m.outline - stretchSum m.removed
def error : ℝ := scale*errSum (faces m.tiles)+debt (exterior m.first m.rest)

def Sharp (p : ℕ) : Prop :=
  m.b=p ∧ m.removed=[] ∧ m.P=2*(p:ℝ) ∧ ∀ f ∈ faces m.tiles, f.Equi

theorem error_lower : (m.r:ℝ) ≤ m.error := by
  have he := mul_le_mul_of_nonneg_left (peel_bounds m.peels).2 scale_pos.le
  unfold error
  linarith [congrArg (fun x => x * (m.r:ℝ)) scale_pi,debt_nonneg (exterior m.first m.rest)]

theorem basic : candidate n m.b + 2*alpha*m.error ≤ m.A+m.P ∧
    (m.A+m.P ≤ candidate n m.b + 2*alpha*m.error →
      m.removed=[] ∧ m.outline=2*(m.b:ℝ) ∧
      ∀ f ∈ faces m.tiles, f.Equi ∨ f.RightIso) := by
  have ho : 2*(m.b:ℝ) ≤ m.outline := (border_min m.paved.lengths).1
  have he : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,b]
    exact_mod_cast m.euler
  have hi : ((faces m.tiles).length:ℝ)*√3+2*(m.b:ℝ)=candidate n m.b := by
    unfold candidate alpha
    linarith [congrArg (fun x => x*√3) he]
  have hr : 2*alpha*m.error=β*errSum (faces m.tiles)+
      2*(2-√3)*debt (exterior m.first m.rest) := by
    rw [error,alpha,← rate];ring
  have hc := m.cuts.account
  have ht := hc.1
  have hg := grouped_area m.paired
  rw [hr,A,P]
  constructor
  · linarith
  intro hu
  exact ⟨hc.2 (by linarith), by linarith, face_slack m.paired (by linarith)⟩

theorem close_round (L : ℕ) (hl : (L+2)^2+3 < 12*n)
    (hc : m.A+m.P ≤ candidate n (L+1)) :
    L ≤ m.b ∧ ¬Exceptional n m.b := by
  have hk : L ≤ m.b+m.r := floor_bound hl (isoperimetric (peel_bounds m.peels).1)
  have hkr : (L:ℝ) ≤ m.b+(m.r:ℝ) := by exact_mod_cast hk
  have hd : (m.b:ℝ)+2*m.error ≤ L+1 := by
    apply le_of_mul_le_mul_left _ alpha_pos
    have hi := m.basic.1
    simp only [candidate,Nat.cast_add,Nat.cast_one] at hi hc
    linarith
  have hlow := m.error_lower
  have ht : m.error ≤ 1 := by linarith
  have hf : ∃ x y z : ℤ, (m.b:ℤ)^2-6*m.tiles.length=form x y z := by
    rcases ht.eq_or_lt with h|h
    · have he : m.A+m.P ≤ candidate n m.b+2*alpha*m.error := by
        have hp := mul_le_mul_of_nonneg_left hkr alpha_pos.le
        have hr := mul_le_mul_of_nonneg_left hlow alpha_pos.le
        simp only [candidate,Nat.cast_add,Nat.cast_one] at hc ⊢
        linarith [congrArg (fun x => alpha*x) h]
      obtain ⟨hr,hb,hs⟩ := m.basic.2 he
      have hg : debt (exterior m.first m.rest) ≤ 0 := by
        have ha := m.cuts.account.1
        rw [hr] at ha
        simp only [areaSum,stretchSum,List.map_nil,List.sum_nil,sub_zero] at ha
        apply nonpos_of_mul_nonpos_right ha
        linarith [rt3_bounds.2]
      exact round_limit m.paved (by unfold error at h; linarith [debt_nonneg (exterior m.first m.rest)]) hg hb.le
        (fun a ha => hs a.f (List.mem_map_of_mem ha))
    exact round_small m.paved h
  have ho := repr_bound (n:=n) (b:=m.b) m.euler hf
  exact ⟨floor_bound hl ho.1,ho.2⟩

theorem value_iff (p : ℕ) (hb : p ≤ m.b) :
    candidate n p ≤ m.A+m.P ∧ (m.A+m.P=candidate n p ↔ m.Sharp p) := by
  have ho : 0 ≤ m.error := (Nat.cast_nonneg m.r).trans m.error_lower
  have hm := m.basic.1
  have hp : candidate n p ≤ candidate n m.b := by
    unfold candidate
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) alpha_pos.le)
  have hw := mul_nonneg alpha_pos.le ho
  refine ⟨by linarith,?_,?_⟩
  · intro hv
    have hz : m.error ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ alpha_pos
      linarith
    have he : (m.b:ℝ) ≤ p := by
      apply le_of_mul_le_mul_left _ alpha_pos
      unfold candidate at hm hv
      linarith
    have hk : m.b=p := Nat.le_antisymm (by exact_mod_cast he) hb
    obtain ⟨hr,hb',ht⟩ := m.basic.2 (by linarith)
    have hd : errSum (faces m.tiles) ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ scale_pos
      unfold error at hz
      linarith [debt_nonneg (exterior m.first m.rest)]
    exact ⟨hk,hr,by simp [P,hr,hb',hk,stretchSum],zero_equi hd ht⟩
  rintro ⟨h1,h2,h3,h4⟩
  have he : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,b]
    exact_mod_cast m.euler
  rw [h1] at he
  rw [h3,A,h2,equi_sum h4]
  simp only [areaSum,List.map_nil,List.sum_nil,candidate,alpha]
  linarith [congrArg (fun x => x*√3) he]

end Mesh

/-- floor(sqrt(12n-4))-2 = ceil(sqrt(12n-3))-3 for n ≥ 2. -/
def threshold (n : ℕ) := Nat.sqrt (12*n-4) - 2

theorem threshold_bounds {n : ℕ} (hn : 2 ≤ n) :
    (threshold n + 2)^2+3 < 12*n ∧ 12*n ≤ cap (threshold n) := by
  have h : 2 ≤ Nat.sqrt (12*n-4) := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hv : threshold n + 2 = Nat.sqrt (12*n-4) := Nat.sub_add_cancel h
  have hu : threshold n + 3 = (Nat.sqrt (12*n-4)).succ := by omega
  rw [hv,cap,hu]
  have := Nat.sqrt_le' (12*n-4)
  have := Nat.lt_succ_sqrt' (12*n-4)
  omega

open scoped Classical in
def bestSteps (n : ℕ) :=
  if Exceptional n (threshold n) then threshold n + 1 else threshold n

theorem candidate_mono (n : ℕ) {p q : ℕ} (h : p ≤ q) :
    candidate n p ≤ candidate n q :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast h) alpha_pos.le)

/-- Full bound and both equality directions on an abstract mesh certificate.
Admissible real configurations supply these certificates in the paper. -/
theorem certificate_theorem {n : ℕ} (hn : 2 ≤ n) (m : Mesh n) :
    candidate n (bestSteps n) ≤ m.A+m.P ∧
    (m.A+m.P = candidate n (bestSteps n) ↔ m.Sharp (bestSteps n)) := by
  rcases le_or_gt (m.A+m.P) (candidate n (threshold n+1)) with hc|hc
  · have ht := m.close_round _ (threshold_bounds hn).1 hc
    apply m.value_iff
    unfold bestSteps
    split
    · rename_i he
      exact Nat.succ_le_of_lt (lt_of_le_of_ne ht.1 (fun h => ht.2 (h ▸ he)))
    exact ht.1
  have hs : bestSteps n ≤ threshold n + 1 := by unfold bestSteps; split <;> omega
  have ht := (candidate_mono n hs).trans_lt hc
  refine ⟨ht.le, fun h => False.elim (ht.ne' h), fun h => ?_⟩
  exact (m.value_iff _ h.1.ge).2.mpr h

theorem exceptional_121 (m : Mesh 121) :
    74+203*√3+π ≤ m.A+m.P+π ∧
    (m.A+m.P+π = 74+203*√3+π ↔ m.Sharp 37) := by
  have hx : threshold 121 = 36 := by
    have ha : 38 ≤ Nat.sqrt (12*121-4) := Nat.le_sqrt'.mpr (by decide)
    have hb : Nat.sqrt (12*121-4) < 39 := Nat.sqrt_lt'.mpr (by decide)
    unfold threshold
    omega
  have h : Exceptional 121 (threshold 121) := ⟨0,2,by rw [hx]; decide⟩
  have he : bestSteps 121=37 := by rw [bestSteps,ite_eq_left h,hx]
  have ht := certificate_theorem (by decide : 2 ≤ 121) m
  rw [he] at ht
  have hl : candidate 121 37=74+203*√3 := by norm_num [candidate,alpha]; ring
  rw [hl] at ht
  exact ⟨by linarith [ht.1], by rw [add_left_inj]; exact ht.2⟩

end GroemerDisks
end

-- GroemerDisks.Stability
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Cost of distorting one equilateral triangle. The two ratios correspond
to the base and the altitude when both adjacent sides are initially two. -/

theorem rt2_sq : (√2 : ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
theorem rt2_bounds : (1.414 : ℝ) < √2 ∧ (√2 : ℝ) < 1.415 := by
  constructor <;> nlinarith [rt2_sq,Real.sqrt_nonneg (2:ℝ)]

def κ : ℝ := (2*√2-2)/alpha
theorem kappa_alpha : κ*alpha=2*√2-2 := div_mul_cancel₀ _ alpha_pos.ne'
theorem kappa_gt : 3 < κ := by
  apply lt_of_mul_lt_mul_right _ alpha_pos.le
  rw [kappa_alpha]
  unfold alpha
  linarith [rt2_bounds.1,rt3_bounds.1]

/-- Chord in a quadrant circle with endpoints (1,√3) and (√2,√2). -/
theorem circle_mix {u s t : ℝ} (h : u^2+s^2=4) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : u=1+(√2-1)*t) :
    √3-(√3-√2)*t ≤ s ∧ √3+alpha*t ≤ u*s := by
  have hv : √3-(√3-√2)*t ≤ s := by
    have ha := mul_nonneg (add_nonneg (sq_nonneg (√2-1)) (sq_nonneg (√3-√2)))
      (mul_nonneg ht (sub_nonneg.mpr ht'))
    have he : s^2-(√3-(√3-√2)*t)^2 =
        ((√2-1)^2+(√3-√2)^2)*(t*(1-t)) := by
      rw [hu] at h
      linear_combination h + (t-1)*rt3_sq - 2*t*rt2_sq
    nlinarith
  refine ⟨hv,?_⟩
  have hb : 0 ≤ √2-1 := by linarith [rt2_bounds.1]
  have hc : 0 ≤ √3-√2 := by linarith [rt3_bounds.1,rt2_bounds.2]
  have hd : 0 ≤ u := by rw [hu]; positivity
  have hf := mul_nonneg (mul_nonneg hb hc) (mul_nonneg ht (sub_nonneg.mpr ht'))
  have hm := mul_le_mul_of_nonneg_left hv hd
  rw [hu] at hm ⊢
  unfold alpha
  linarith [congrArg (· * t) rt2_sq]

namespace Face
variable (f : Face)

def baseRatio := 2*sin (f.x/2)
def altRatio := 2*cos (f.x/2)/√3
def extra := f.b+f.c-4

theorem shape_bounds (hh : f.x ≤ π/2) :
    1 ≤ f.baseRatio ∧ f.baseRatio ≤ √2 ∧ 0 ≤ f.altRatio ∧ f.altRatio ≤ 1 := by
  have hl : π/6 ≤ f.x/2 := by linarith [f.xbig]
  have hu : f.x/2 ≤ π/4 := by linarith
  have h1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith [pi_pos]) hl
  have h2 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith [pi_pos]) hu
  have h3 := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos])
    (by linarith [pi_pos]) hl
  have h4 := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_pos] : -(π/2) ≤ f.x/2) (by linarith [pi_pos])
  rw [sin_pi_div_six] at h1
  rw [sin_pi_div_four] at h2
  rw [cos_pi_div_six] at h3
  unfold baseRatio altRatio
  exact ⟨by linarith,by linarith,by positivity,(div_le_iff₀ (by positivity : 0 < √3)).mpr
    (by linarith)⟩

theorem shape_cost (hh : f.x ≤ π/2) :
    0 ≤ f.extra ∧ 0 ≤ f.area-√3 ∧
    2*(f.baseRatio-1)+f.extra ≤ κ*(f.area-√3) ∧
    2*(1-f.altRatio)+f.extra ≤ 10/7*(f.area-√3) := by
  obtain ⟨hl,hu,_,_⟩ := f.shape_bounds hh
  let t := (f.baseRatio-1)/(√2-1)
  have hr : 0 < √2-1 := by linarith [rt2_bounds.1]
  have ht : 0 ≤ t := div_nonneg (by linarith) hr.le
  have ht' : t ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
  have ht0 : f.baseRatio=1+(√2-1)*t := by
    rw [show (√2-1)*t=f.baseRatio-1 from mul_div_cancel₀ _ hr.ne']
    ring
  have hcos := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_pos,f.xpos] : -(π/2) ≤ f.x/2) (by linarith [pi_pos])
  have hsum : f.baseRatio^2+(2*cos (f.x/2))^2=4 := by
    unfold baseRatio
    linarith [sin_sq_add_cos_sq (f.x/2)]
  obtain ⟨h0,h1⟩ := circle_mix hsum (by positivity) ht ht' ht0
  have hex : 0 ≤ f.extra := by unfold extra; linarith [f.b2,f.c2]
  have hs : 0.8 ≤ sin f.x := by
    have h := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hh f.xbig
    rw [sin_pi_div_three] at h
    linarith [rt3_bounds.1]
  have hc : √3 + alpha*t + 0.8*f.extra ≤ f.area := by
    have hprod : 4+2*f.extra ≤ f.b*f.c := by unfold extra; nlinarith [f.c2,f.b2]
    have hsin : f.baseRatio*(2*cos (f.x/2))=2*sin f.x := by
      unfold baseRatio
      linarith [sin_two_mul (f.x/2),show sin (2*(f.x/2))=sin f.x by congr 1; ring]
    rw [hsin] at h1
    unfold area
    linarith [mul_le_mul_of_nonneg_right hprod f.sx.le,mul_le_mul_of_nonneg_right hs hex]
  have he : 2*(1-f.altRatio) ≤ 10/7*alpha*t := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<√3)
    have ha : √3*f.altRatio=2*cos (f.x/2) := mul_div_cancel₀ _ (by positivity)
    have hb : 2*(√3-√2) ≤ 10/7*√3*alpha := by
      unfold alpha
      linarith [rt2_bounds.1,rt3_bounds.1,rt3_sq]
    linarith [mul_le_mul_of_nonneg_right hb ht]
  refine ⟨hex,by linarith [mul_nonneg alpha_pos.le ht],?_,by linarith⟩
  have hk := kappa_gt
  linarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ κ),
    congrArg (· * t) kappa_alpha, mul_le_mul_of_nonneg_right hk.le hex]

/-- Local length comparison for corresponding chords via the isosceles
intermediate triangle. Lengths and ratios are real scalars. -/
theorem chord_cost (hh : f.x ≤ π/2) {l mid actual : ℝ} (hl : l ≤ 2)
    (hx : mid ≤ f.baseRatio*l) (hy : f.altRatio*l ≤ mid)
    (he : |actual-mid| ≤ f.extra) :
    actual-l ≤ κ*(f.area-√3) ∧ l-actual ≤ 10/7*(f.area-√3) := by
  obtain ⟨h1,_,_,h2⟩ := f.shape_bounds hh
  obtain ⟨_,_,h3,h4⟩ := f.shape_cost hh
  rw [abs_le] at he
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h1)]
  linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h2)]

end Face

theorem contact_cutoff {δ a b : ℝ} (h : δ < alpha)
    (h1 : a-b ≤ κ*δ) (h2 : b-a ≤ 10/7*δ) (hb : b=2 ∨ 2*√3 ≤ b) :
    a < 2*√2 ↔ b=2 := by
  constructor
  · intro ha
    rcases hb with he|he
    · exact he
    unfold alpha at h
    linarith [rt3_bounds.1,rt2_bounds.2]
  intro he
  linarith [mul_lt_mul_of_pos_left h (by linarith [kappa_gt] : 0 < κ),kappa_alpha]

end GroemerDisks
end

-- GroemerDisks.Routes
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Finite sums for the near-minimum theorem. A route uses each face
at most once, with unused faces padded by zero chords. -/

structure Chord where
  f : Face
  model : ℝ
  mid : ℝ
  actual : ℝ
  small : model ≤ 2
  upper : mid ≤ f.baseRatio*model
  lower : f.altRatio*model ≤ mid
  compare : |actual-mid| ≤ f.extra

def spent (fs : List Face) : ℝ := areaSum fs-(fs.length:ℝ)*√3
def modelSum (u : List Chord) := (u.map Chord.model).sum
def actualSum (u : List Chord) := (u.map Chord.actual).sum

theorem route_cost (u : List Chord) (fs : List Face)
    (matchup : (u.map Chord.f).Perm fs)
    (ha : ∀ f ∈ fs, f.x ≤ π/2) :
    actualSum u-modelSum u ≤ κ*spent fs ∧
    modelSum u-actualSum u ≤ 10/7*spent fs := by
  have hm : spent fs=spent (u.map Chord.f) := by
    rw [spent,spent,← matchup.length_eq,areaSum,areaSum,(matchup.map Face.area).sum_eq]
  have hu : ∀ f ∈ u.map Chord.f, f.x ≤ π/2 :=
    fun f h => ha f (matchup.mem_iff.mp h)
  rw [hm]
  clear matchup hm
  induction u with
  | nil => simp [actualSum,modelSum,spent,areaSum]
  | cons a u ih =>
    have h := a.f.chord_cost (hu _ (by simp)) a.small a.upper a.lower a.compare
    obtain ⟨h1,h2⟩ := ih (fun f hf => hu f (by simp [hf]))
    simp only [actualSum,modelSum,spent,areaSum,List.map_cons,List.sum_cons,
      List.length_cons,Nat.cast_add,Nat.cast_one] at h1 h2 ⊢
    constructor <;> linarith [h.1,h.2]

theorem all_acute {fs : List Face} (h : scale*errSum fs < 1/2) :
    ∀ f ∈ fs, f.x ≤ π/2 := by
  intro f hf
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hf
  rw [show errSum (u++f::v)=errSum u+(f.dev+errSum v) by simp [errSum]] at h
  have he : f.x-π/3 ≤ f.dev := le_max_left _ _
  apply le_of_mul_le_mul_left _ scale_pos
  linarith [scale_pi,mul_le_mul_of_nonneg_left he scale_pos.le,
    mul_nonneg scale_pos.le (err_nonneg u),mul_nonneg scale_pos.le (err_nonneg v)]

namespace Mesh
variable {n : ℕ} (m : Mesh n)

def excess : ℝ := m.A+m.P-candidate n (bestSteps n)

/-- This extra geometric estimate is needed only for exceptional n, at
r = 1. It comes from a vertex of low degree and its opposite edges. -/
def StarBound : Prop := Exceptional n (threshold n) → m.r=1 →
  candidate n m.b+3*alpha ≤ m.A+m.P

theorem near_steps (hn : 2 ≤ n) (h : m.excess < alpha) (hs : m.StarBound) :
    m.b=bestSteps n ∧ m.error < 1/2 := by
  have hu : m.A+m.P < candidate n (bestSteps n)+alpha := by unfold excess at h;linarith
  have hk : threshold n ≤ m.b+m.r := floor_bound (threshold_bounds hn).1 (isoperimetric (peel_bounds m.peels).1)
  have hd : (m.b:ℝ)+2*m.error < (bestSteps n:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ alpha_pos.le
    have hi := m.basic.1
    unfold candidate at hu hi
    linarith
  have hr := m.error_lower
  have hi : m.b+2*m.r < bestSteps n+1 := by
    have hh : (m.b:ℝ)+2*(m.r:ℝ) < (bestSteps n:ℝ)+1 := by linarith
    exact_mod_cast hh
  have hl : m.b=bestSteps n := by
    by_cases he : Exceptional n (threshold n)
    · have hq : bestSteps n = threshold n+1 := by rw [bestSteps,ite_eq_left he]
      have hr0 : m.r=0 := by
        by_contra hh
        have hh1 : m.r=1 := by omega
        have ho := hs he hh1
        have hb : bestSteps n=m.b+2 := by omega
        rw [hb] at hu
        simp only [candidate,Nat.cast_add,Nat.cast_ofNat] at hu ho
        linarith
      have hsm : m.error < 1 := by
        have hx : (threshold n:ℝ) ≤ m.b := by
          exact_mod_cast (by omega : threshold n ≤ m.b)
        rw [hq,Nat.cast_add,Nat.cast_one] at hd
        linarith
      have hf := round_small m.paved hsm
      have hg : ¬Exceptional n m.b := (repr_bound m.euler hf).2
      have hx : threshold n ≠ m.b := fun q => hg (q ▸ he)
      omega
    have hq : bestSteps n = threshold n := by rw [bestSteps,ite_eq_right he]
    omega
  exact ⟨hl,by rw [hl] at hd;linarith⟩

/-- Given two straightest routes, one in the model and one in the trimmed
graph, the distance estimates use the total area excess only once. -/
theorem distance_stability (hn : 2 ≤ n) (h : m.excess < alpha) (hs : m.StarBound)
    (u v : List Chord) (hu : (u.map Chord.f).Perm (faces m.tiles))
    (hv : (v.map Chord.f).Perm (faces m.tiles)) {a b : ℝ}
    (hu1 : modelSum u=b) (hu2 : a ≤ actualSum u)
    (hv1 : b ≤ modelSum v) (hv2 : actualSum v ≤ a + stretchSum m.removed) :
    a-b ≤ κ*m.excess ∧ b-a ≤ 10/7*m.excess := by
  obtain ⟨hb,he⟩ := m.near_steps hn h hs
  unfold error at he
  have ha : scale*errSum (faces m.tiles) < 1/2 :=
    by linarith [debt_nonneg (exterior m.first m.rest)]
  have h1 := (route_cost u _ hu (all_acute ha)).1
  have h2 := (route_cost v _ hv (all_acute ha)).2
  have heul : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,Mesh.b]
    exact_mod_cast m.euler
  have hp : 2*(m.b:ℝ) ≤ m.outline := (border_min m.paved.lengths).1
  have ht : spent (faces m.tiles)+ (areaSum m.removed-stretchSum m.removed) ≤ m.excess := by
    rw [excess,← hb,candidate,alpha,A,P,spent]
    linarith [congrArg (fun x => x*√3) heul]
  have hd : spent (faces m.tiles) ≤ m.excess := by
    have g := m.cuts.account.1
    have z := mul_nonneg (show 0 ≤ 2*(2-√3) by linarith [rt3_bounds.2])
      (debt_nonneg (exterior m.first m.rest))
    linarith
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hd (by linarith [kappa_gt] : 0 ≤ κ)],
    by linarith [m.cuts.detour]⟩

end Mesh

end GroemerDisks
end

-- GroemerDisks.Limit
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! A tie in the area estimate leaves only equilateral triangles and
halves of squares. Round the legs of each square and use the corresponding
diagonal of the resulting rhombus, regardless of the number of squares. -/

def diag (i j : ℤ) : Walk :=
  ⟨-(dir i).x-(dir j).x,-(dir i).y-(dir j).y,0⟩

theorem diag_loop (i j : ℤ) (h : j=i+1 ∨ j=i+2) :
    merge (diag i j) (merge (dir i) (dir j)) = loop 1 := by
  have hi : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 := by omega
  unfold diag
  rcases h with rfl|rfl
  · rw [dir_congr (show i%6=(i%6)%6 by omega),
        dir_congr (show (i+1)%6=(i%6+1)%6 by omega)]
    rcases hi with h|h|h|h|h|h <;> rw [h] <;> decide
  rw [dir_congr (show i%6=(i%6)%6 by omega),
      dir_congr (show (i+2)%6=(i%6+2)%6 by omega)]
  rcases hi with h|h|h|h|h|h <;> rw [h] <;> decide

theorem diag_reverse (i j : ℤ) :
    merge (diag i j) (diag (i+3) (j+3))=loop 0 := by
  have hi := (dir_corners i).1
  have hj := (dir_corners j).1
  simp only [merge,loop,Walk.mk.injEq,diag] at hi hj ⊢
  obtain ⟨hi,hu,_⟩ := hi
  obtain ⟨hj,hv,_⟩ := hj
  rw [show (dir (i+3)).x= -(dir i).x by omega,show (dir (i+3)).y= -(dir i).y by omega,
      show (dir (j+3)).x= -(dir j).x by omega,show (dir (j+3)).y= -(dir j).y by omega]
  constructor
  · ring
  constructor <;> ring

def mapped (t : ℝ) (r : Ray) : Walk :=
  if 2 < r.len then diag ⌊r.h+9/4+t⌋ ⌊r.h+15/4+t⌋ else dir (index t r)

theorem mapped_back (t : ℝ) (r : Ray) :
    merge (mapped t r) (mapped t r.back) = loop 0 := by
  unfold mapped
  by_cases h : 2 < r.len
  · rw [ite_eq_left h,ite_eq_left (show 2 < r.back.len from h)]
    simp only [Ray.back]
    rw [show r.h+3+9/4+t=r.h+9/4+t+3 by ring,
        show r.h+3+15/4+t=r.h+15/4+t+3 by ring,Int.floor_add_ofNat,Int.floor_add_ofNat]
    exact diag_reverse _ _
  rw [ite_eq_right h,ite_eq_right (show ¬2 < r.back.len from h),index_back]
  exact (dir_corners _).1

theorem mapped_lift (t : ℝ) (r : Ray) (k : ℤ) : mapped t (r.lift k)=mapped t r := by
  unfold mapped
  by_cases h : 2 < r.len
  · rw [ite_eq_left h,ite_eq_left (show 2 < (r.lift k).len from h)]
    simp only [Ray.lift]
    rw [show r.h+6*k+9/4+t=r.h+9/4+t+↑(6*k:ℤ) by push_cast; ring,
        show r.h+6*k+15/4+t=r.h+15/4+t+↑(6*k:ℤ) by push_cast; ring,
        Int.floor_add_intCast,Int.floor_add_intCast,diag,diag]
    rw [dir_congr (show (⌊r.h+9/4+t⌋+6*k)%6=⌊r.h+9/4+t⌋%6 by omega),
        dir_congr (show (⌊r.h+15/4+t⌋+6*k)%6=⌊r.h+15/4+t⌋%6 by omega)]
  rw [ite_eq_right h,ite_eq_right (show ¬2 < (r.lift k).len from h),index_lift]
  apply dir_congr
  omega

def walkMap (t : ℝ) : List Ray → Walk
  | [] => loop 0
  | r::l => merge (mapped t r) (walkMap t l)

theorem map_join (t : ℝ) (u v : List Ray) :
    walkMap t (u++v) = merge (walkMap t u) (walkMap t v) := by
  induction u with
  | nil => simp [walkMap,loop,merge]
  | cons a l ih => simp only [List.cons_append,walkMap,ih,merge_assoc]

theorem map_short (t : ℝ) {w : List Ray} (h : ∀ r ∈ w, r.len=2) :
    walkMap t w=tally t w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    specialize ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp [walkMap,ih,mapped,h a (List.mem_cons_self ..),tally,trace]

theorem Tile.map_loop (a : Tile) (t : ℝ) (h : a.f.Equi ∨ a.f.RightIso) :
    walkMap t a.word = loop 1 := by
  rcases h with h|h
  · rw [map_short t (by simp [word,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2])]
    apply a.unit_loop
    rw [Band.free,sub_eq_zero.mp (a.equi_zero h)]
  have hu : a.u = 1/4 := by
    unfold u
    rw [h.2.1,h.2.2.1,ite_self]
    linarith [scale_pi]
  have hv : a.v = -1/4 := by
    unfold v
    rw [h.2.1,h.2.2.1,ite_self]
    linarith [scale_pi]
  have hl : 2 < a.f.a := by nlinarith [h.2.2.2.1,a.f.a2]
  have hi : ∀ w, merge w (loop 0)=w := by intro w; simp [merge,loop]
  simp only [word,walkMap,hi,mapped,hl,↓reduceIte,h.2.2.2.2.1,h.2.2.2.2.2,ite_self,
    lt_self_iff_false,index,hu,hv,show a.h+1/4+2=a.h+9/4 by ring,
    show a.h+ -1/4+4=a.h+15/4 by ring]
  apply diag_loop
  have h1 : (⌊a.h+9/4+t⌋:ℝ) < ⌊a.h+15/4+t⌋ := by
    linarith [Int.floor_le (a.h+9/4+t),Int.lt_floor_add_one (a.h+15/4+t)]
  have h2 : (⌊a.h+15/4+t⌋:ℝ) < ⌊a.h+9/4+t⌋+3 := by
    linarith [Int.floor_le (a.h+15/4+t),Int.lt_floor_add_one (a.h+9/4+t)]
  have hi1 : ⌊a.h+9/4+t⌋ < ⌊a.h+15/4+t⌋ := by exact_mod_cast h1
  have hi2 : ⌊a.h+15/4+t⌋ < ⌊a.h+9/4+t⌋+3 := by exact_mod_cast h2
  omega

theorem Paved.map_area {fs w} (p : Paved fs w) (t : ℝ)
    (he : ∀ a ∈ fs, a.f.Equi ∨ a.f.RightIso) : walkMap t w=loop fs.length := by
  induction p with
  | empty => simp [walkMap]
  | pair a h =>
    have hi : ∀ w, merge w (loop 0)=w := by intro w; simp [merge,loop]
    simp only [walkMap,hi,mapped_back,List.length_nil,Nat.cast_zero]
  | cell f => simpa using f.map_loop t (he f (by simp))
  | join _ _ ih jh =>
    specialize ih (fun a ha => he a (List.mem_append_left _ ha))
    specialize jh (fun a ha => he a (List.mem_append_right _ ha))
    rw [map_join,ih,jh]
    simp [loop,merge]
  | cycle _ ih =>
    specialize ih he
    rw [map_join] at ih ⊢
    exact loop_rotate ih
  | erase _ ih =>
    specialize ih he
    rw [walkMap,walkMap,← merge_assoc,mapped_back] at ih
    rw [show ∀ w, merge (loop 0) w=w by intro u; simp [merge,loop]] at ih
    exact ih
  | lift _ _ ih =>
    rw [walkMap,mapped_lift]
    exact ih he
  | order _ perm ih =>
    rw [← perm.length_eq]
    exact ih (fun a ha => he a (perm.mem_iff.mp ha))

theorem mosaic_form {fs : List Tile} {r : Ray} {w : List Ray}
    (p : Paved fs (r::w)) (hg : debt (exterior r w) ≤ 0)
    (hb : border (r::w) ≤ 2*((r::w).length:ℝ))
    (he : ∀ a ∈ fs, a.f.Equi ∨ a.f.RightIso) :
    ∃ x y z : ℤ, ((r::w).length:ℤ)^2-6*fs.length=form x y z := by
  let s := -r.h
  have h0 : ⌊r.h+s⌋=0 := by simp [s]
  have hs : Free (declines r.h (chain r w)) s :=
    no_width (by rw [declines_width]; exact hg) s
  have h6 : ⌊r.h+6+s⌋=6 := by
    rw [show r.h+6+s=r.h+s+6 by ring,Int.floor_add_ofNat,h0,zero_add]
  have hl := declines_sorted (x:=r.h) (l:=chain r w) (t:=s)
    hs
  have hw : (r.h::chain r w).map (fun y => ⌊y+s⌋) =
      0::(w.map (index s) ++ [6]) := by
    simp only [chain,List.map_append,List.map_cons,List.map_nil,List.map_map,
      Function.comp_def,h0,h6]
    rfl
  rw [hw,List.pairwise_cons] at hl
  have ht := p.map_area s he
  rw [map_short s ((border_min p.lengths).2 hb)] at ht
  unfold tally at ht
  let u := (r::w).map (index s)
  have hu : u=0::w.map (index s) := by simp [u,index,h0]
  have hg := List.pairwise_append.mp hl.2
  have h1 : u.Pairwise (· ≤ ·) := by
    rw [hu,List.pairwise_cons]
    exact ⟨fun i hi => hl.1 i (List.mem_append_left _ hi),hg.1⟩
  have h2 : ∀ i ∈ u, 0 ≤ i ∧ i ≤ 6 := by
    rw [hu]
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hm
    · decide
    exact ⟨hl.1 i (List.mem_append_left _ hm), hg.2.2 i hm 6 (by simp)⟩
  simpa only [u,List.length_map] using trace_form h1 h2 ht


namespace Mesh
variable {n : ℕ} (m : Mesh n)

theorem tie_repr (h : m.A+m.P ≤ candidate n m.b + 2*alpha*m.error) :
    12*n ≤ cap m.b ∧ ¬Exceptional n m.b := by
  obtain ⟨hr,hb,hs⟩ := m.basic.2 h
  have hg : debt (exterior m.first m.rest) ≤ 0 := by
    have ha := m.cuts.account.1
    rw [hr] at ha
    simp only [areaSum,stretchSum,List.map_nil,List.sum_nil,sub_zero] at ha
    apply nonpos_of_mul_nonpos_right ha
    linarith [rt3_bounds.2]
  exact repr_bound m.euler (mosaic_form m.paved hg hb.le
    (fun a ha => hs a.f (List.mem_map_of_mem ha)))

/-- The stronger star cost is needed in just one exceptional case. -/
def StrictStar : Prop := Exceptional n (threshold n) → m.r=1 → m.b+1=threshold n →
    candidate n m.b+3*alpha < m.A+m.P

theorem closed_steps (hn : 2 ≤ n) (h : m.excess ≤ alpha) (hs : m.StrictStar) :
    (m.b=bestSteps n ∧ m.error ≤ 1/2) ∨ (m.excess=alpha ∧ m.Sharp (bestSteps n+1)) := by
  have hl := (threshold_bounds hn).1
  have hk : threshold n ≤ m.b+m.r := floor_bound hl (isoperimetric (peel_bounds m.peels).1)
  have hu : m.A+m.P ≤ candidate n (bestSteps n+1) := by
    unfold excess at h
    simp only [candidate,Nat.cast_add,Nat.cast_one] at h ⊢
    linarith
  have hd : (m.b:ℝ)+2*m.error ≤ (bestSteps n:ℝ)+1 := by
    apply le_of_mul_le_mul_left _ alpha_pos
    have hi := m.basic.1
    simp only [candidate,Nat.cast_add,Nat.cast_one] at hi hu
    linarith
  have hr := m.error_lower
  have hi : m.b+2*m.r ≤ bestSteps n+1 := by
    have hh : (m.b:ℝ)+2*(m.r:ℝ) ≤ (bestSteps n:ℝ)+1 := by linarith
    exact_mod_cast hh
  have hb : bestSteps n ≤ m.b := by
    by_cases he : Exceptional n (threshold n)
    · have hq : bestSteps n = threshold n+1 := by rw [bestSteps,ite_eq_left he]
      by_contra! hlow
      have hn1 : m.b+1 ≠ threshold n := by
        intro h1
        have ht := hs he (by omega) h1
        rw [show bestSteps n+1=m.b+3 by omega] at hu
        simp only [candidate,Nat.cast_add,Nat.cast_ofNat] at ht hu
        linarith
      have hf : 12*n ≤ cap m.b ∧ ¬Exceptional n m.b := by
        rcases lt_or_ge m.error 1 with hsmall|hbig
        · exact repr_bound m.euler (round_small m.paved hsmall)
        apply m.tie_repr
        apply hu.trans
        have hd' : (bestSteps n:ℝ)+1 ≤ m.b+2*m.error := by
          by_cases h2 : m.b=threshold n
          · rw [h2,hq,Nat.cast_add,Nat.cast_one]; linarith
          have h3 : m.b+2*m.r=bestSteps n+1 := by omega
          have h4 : (m.b:ℝ)+2*m.r=(bestSteps n:ℝ)+1 := by exact_mod_cast h3
          linarith
        simp only [candidate,Nat.cast_add,Nat.cast_one]
        linarith [mul_le_mul_of_nonneg_left hd' alpha_pos.le]
      have hb := floor_bound hl hf.1
      exact hf.2 ((show threshold n=m.b by omega) ▸ he)
    rw [bestSteps,ite_eq_right he]
    exact (m.close_round _ hl (by rwa [bestSteps,ite_eq_right he] at hu)).1
  by_cases ht : m.b=bestSteps n
  · exact Or.inl ⟨ht,by rw [ht] at hd; linarith⟩
  have hb' : bestSteps n+1 ≤ m.b := by omega
  have heq := hu.antisymm (m.value_iff _ hb').1
  refine Or.inr ⟨?_,(m.value_iff _ hb').2.mp heq⟩
  rw [excess,heq]
  simp only [candidate,Nat.cast_add,Nat.cast_one]
  ring

end Mesh

/-- A nonobtuse triangle with a long side has area at least two. -/
theorem Face.long_area (f : Face) (h : f.x ≤ π/2) (hl : 2*√2 ≤ f.a) :
    2 ≤ f.area := by
  have ha : 8 ≤ f.a^2 := by nlinarith [rt2_sq,rt2_bounds.1]
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_pos,f.xpos] : -(π/2) ≤ f.x) h
  have hs : √3/2 ≤ sin f.x := by
    rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h f.xbig
  have hm : 4 ≤ f.b*f.c := by nlinarith [f.b2,f.c2]
  unfold Face.area
  by_cases hh : 5 ≤ f.b*f.c
  · linarith [mul_le_mul_of_nonneg_right hh f.sx.le,rt3_bounds.1]
  have hx : 0 ≤ f.b*f.c*cos f.x := mul_nonneg (by linarith) hc
  have hy : f.b*f.c*cos f.x ≤ 8 := by
    linarith [mul_le_mul_of_nonneg_left (cos_le_one f.x) (by linarith : 0 ≤ f.b*f.c)]
  have hz := mul_nonneg (show 0 ≤ f.b^2-4 by nlinarith [f.b2])
    (show 0 ≤ f.c^2-4 by nlinarith [f.c2])
  have hw : 16 ≤ (f.b*f.c*sin f.x)^2 := by
    have ht := congrArg (fun u => u*(f.b*f.c)^2) (sin_sq_add_cos_sq f.x)
    linarith [ht,hz,f.coslaw,mul_nonneg hx (sub_nonneg.mpr hy)]
  nlinarith [mul_nonneg (show 0 ≤ f.b*f.c by linarith) f.sx.le]

def flag (l : ℝ) : ℕ := if 2*√2 ≤ l then 1 else 0
def flagged (w : List Ray) : ℕ := (w.map fun r => flag r.len).sum
def flags (fs : List Tile) : ℕ := (fs.map fun a => flagged a.word).sum

theorem Tile.flag_total (a : Tile) :
    flagged a.word = flag a.f.a + flag a.f.b + flag a.f.c := by
  cases hh : a.flip <;> simp [flagged,Tile.word,hh] <;> omega

theorem Tile.flag_cost (a : Tile) (hh : a.f.x ≤ π/2) :
    (flagged a.word:ℝ) ≤ 6*(a.f.area-√3) := by
  rw [a.flag_total]
  have hv := a.f.shape_cost hh
  by_cases hb : 2*√2 ≤ a.f.b
  · have hl : (0.8:ℝ) ≤ a.f.extra := by
      unfold Face.extra
      linarith [rt2_bounds.1,a.f.c2]
    have hf (l : ℝ) : (flag l:ℝ) ≤ 1 := by unfold flag; split <;> norm_num
    rw [Nat.cast_add,Nat.cast_add]
    linarith [hf a.f.a,hf a.f.b,hf a.f.c,hv.2.2.2,(a.f.shape_bounds hh).2.2.2]
  have hc : ¬2*√2 ≤ a.f.c := fun h => hb (h.trans a.f.cb)
  simp only [flag,ite_eq_right hb,ite_eq_right hc,add_zero]
  split
  · rename_i ha
    rw [Nat.cast_one]
    linarith [a.f.long_area hh ha,rt3_bounds.2]
  rw [Nat.cast_zero]
  linarith [hv.2.1,hv.1]

theorem Paved.flag_parity {fs w} (p : Paved fs w) :
    flags fs % 2 = flagged w % 2 := by
  induction p with
  | empty => simp [flags,flagged]
  | pair a h => simp [flags,flagged,Ray.back]; omega
  | cell a => simp [flags]
  | join _ _ ih jh =>
    simp only [flags,flagged,List.map_append,List.sum_append] at *
    omega
  | cycle _ ih => simpa [flagged,add_comm] using ih
  | erase _ ih =>
    simp only [flagged,List.map_cons,List.sum_cons,Ray.back] at ih ⊢
    omega
  | lift _ _ ih => simpa [flagged,Ray.lift] using ih
  | order _ perm ih =>
    simp only [flags,← (perm.map (fun a => flagged a.word)).sum_eq]
    exact ih

theorem flags_cost (fs : List Tile) (h : ∀ f ∈ faces fs, f.x ≤ π/2) :
    (flags fs:ℝ) ≤ 6*spent (faces fs) := by
  induction fs with
  | nil => simp [flags,spent,faces,areaSum]
  | cons a fs ih =>
    specialize ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have ha := a.flag_cost (h a.f (List.mem_cons_self ..))
    simp only [flags,spent,faces,List.map_cons,List.sum_cons,Nat.cast_add,areaSum,
      List.length_cons,Nat.cast_one] at ih ⊢
    linarith

theorem flags_zero {fs : List Tile} (h : flags fs=0) :
    ∀ a ∈ fs, a.f.a < 2*√2 := by
  intro a ha
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  simp only [flags,List.map_append,List.map_cons,List.sum_append,List.sum_cons,a.flag_total] at h
  have hf : flag a.f.a = 0 := by omega
  unfold flag at hf
  split at hf
  · contradiction
  exact lt_of_not_ge (by assumption)

theorem short_border {w : List Ray} (h : ∀ a ∈ w, 2 ≤ a.len)
    (he : border w ≤ 2*(w.length:ℝ) + alpha) : ∀ a ∈ w, a.len < 2*√2 := by
  intro a ha
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  have hl := (border_min (w:=u) (fun b hb => h b (List.mem_append_left _ hb))).1
  have hr := (border_min (w:=v) (fun b hb =>
    h b (List.mem_append_right _ (List.mem_cons_of_mem _ hb)))).1
  simp only [alpha,border,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
    List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one] at hl hr he
  linarith [rt2_bounds.1,rt3_bounds.1]

theorem nonobtuse {fs : List Face} (h : scale*errSum fs ≤ 1/2) :
    ∀ f ∈ fs, f.x ≤ π/2 := by
  intro f hf
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hf
  rw [show errSum (u++f::v)=errSum u+(f.dev+errSum v) by simp [errSum]] at h
  have he : f.x-π/3 ≤ f.dev := le_max_left _ _
  apply le_of_mul_le_mul_left _ scale_pos
  linarith [scale_pi,mul_le_mul_of_nonneg_left he scale_pos.le,
    mul_nonneg scale_pos.le (err_nonneg u),mul_nonneg scale_pos.le (err_nonneg v)]

namespace Mesh
variable {n : ℕ} (m : Mesh n)

theorem retained_short (he : m.excess ≤ alpha)
    (hb : m.b=bestSteps n) (hs : m.error ≤ 1/2) :
    (∀ r ∈ m.first::m.rest, r.len < 2*√2) ∧
    (∀ f ∈ faces m.tiles, f.a < 2*√2) := by
  have ha : scale*errSum (faces m.tiles) ≤ 1/2 := by
    unfold error at hs
    linarith [debt_nonneg (exterior m.first m.rest)]
  have hi := flags_cost _ (nonobtuse ha)
  have heul : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,Mesh.b]
    exact_mod_cast m.euler
  have hp : 2*(m.b:ℝ) ≤ m.outline := (border_min m.paved.lengths).1
  have ht : spent (faces m.tiles) + (m.outline - 2*(m.b:ℝ)) ≤ alpha := by
    have g := m.cuts.account.1
    have z := mul_nonneg (show 0 ≤ 2*(2-√3) by linarith [rt3_bounds.2])
      (debt_nonneg (exterior m.first m.rest))
    rw [excess,← hb,candidate,alpha,A,P] at he
    unfold spent alpha
    linarith [congrArg (fun x => x*√3) heul]
  have h1 : m.outline ≤ 2*(m.b:ℝ)+alpha := by linarith [Nat.cast_nonneg (α:=ℝ) (flags m.tiles)]
  have h2 := short_border m.paved.lengths h1
  have hs0 : flagged (m.first::m.rest)=0 := by
    unfold flagged
    apply List.sum_eq_zero
    intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    exact ite_eq_right (not_le.mpr (h2 a ha))
  have hv := m.paved.flag_parity
  rw [hs0] at hv
  have h3 : (flags m.tiles:ℝ) < 2 := by
    unfold alpha at ht
    linarith [rt3_bounds.1]
  have h4 : flags m.tiles < 2 := by exact_mod_cast h3
  have hz : flags m.tiles = 0 := by omega
  refine ⟨h2,?_⟩
  intro f hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  exact flags_zero hz a ha

theorem closed_alternatives (hn : 2 ≤ n) (h : m.excess ≤ alpha) (hs : m.StrictStar) :
    (m.b=bestSteps n ∧ m.error ≤ 1/2 ∧
      (∀ r ∈ m.first::m.rest, r.len < 2*√2) ∧ (∀ f ∈ faces m.tiles, f.a < 2*√2)) ∨
    (m.excess=alpha ∧ m.Sharp (bestSteps n+1)) := by
  rcases m.closed_steps hn h hs with ⟨hb,he⟩|h'
  · exact Or.inl ⟨hb,he,m.retained_short h hb he⟩
  exact Or.inr h'

end Mesh

/-- Squared Euclidean distances in actual coordinates. -/
def sqDist (p q : ℝ × ℝ) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

/-- Every pair below the graph cutoff admits a strictly empty diameter disk. -/
theorem diameter_clear (p q z : ℝ × ℝ) (h : sqDist p q < 8)
    (hp : 4 ≤ sqDist z p) (hq : 4 ≤ sqDist z q) :
    sqDist p q / 4 < sqDist z ((p.1+q.1)/2,(p.2+q.2)/2) := by
  simp only [sqDist] at *
  linarith

end GroemerDisks
end

-- GroemerDisks.Plane
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! The plane is ℂ with its usual metric. For consecutive oriented edges,
the turn is the principal argument of the product of the second by the
conjugate of the first. A positive determinant selects (0,π). -/

def det (u v : ℂ) := u.re*v.im - u.im*v.re
def turn (u v : ℂ) := (conj u * v).arg
def corner (u v : ℂ) := π - turn u v

theorem det_im (u v : ℂ) : det u v = (conj u * v).im := by
  simp [det,Complex.mul_im]
  ring

theorem turn_bounds {u v : ℂ} (h : 0 < det u v) :
    0 < turn u v ∧ turn u v < π := by
  rw [det_im] at h
  unfold turn
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le)
    (fun hz => h.ne (Complex.arg_eq_zero_iff.mp hz.symm).2.symm),
    Complex.arg_lt_pi_iff.mpr (.inr h.ne')⟩

theorem corner_pos {u v : ℂ} (h : 0 < det u v) :
    0 < corner u v := sub_pos.mpr (turn_bounds h).2

theorem turn_class {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (turn u v : Angle) = -(u.arg : Angle) + v.arg := by
  unfold turn
  rw [Complex.arg_mul_coe_angle (by simpa using hu) hv,Complex.arg_conj_coe_angle]

theorem det_sine (u v : ℂ) : ‖u‖*‖v‖*sin (corner u v) = det u v := by
  have h := Complex.norm_mul_sin_arg (conj u * v)
  rw [norm_mul,Complex.norm_conj] at h
  rw [corner,sin_pi_sub,turn,det_im,h]

theorem det_cycle {u v w : ℂ} (hc : u+v+w=0) : det v w=det u v ∧ det w u=det u v := by
  have hw : w= -(u+v) := by rw [← neg_eq_iff_add_eq_zero.mpr hc]
  rw [hw]
  simp only [det,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im]
  constructor <;> ring

theorem corner_sum {u v w : ℂ} (hc : u+v+w=0) (h : 0 < det u v) :
    corner u v + corner v w + corner w u = π := by
  obtain ⟨h1,h2⟩ := det_cycle hc
  have hx := turn_bounds h
  have hy := turn_bounds (h1.symm ▸ h : 0 < det v w)
  have hz := turn_bounds (h2.symm ▸ h : 0 < det w u)
  have hu : u ≠ 0 := by rintro rfl; simp [det] at h
  have hv : v ≠ 0 := by rintro rfl; simp [det] at h
  have hw : w ≠ 0 := by rintro rfl; simp [det] at h1; simp [det] at h; linarith
  have ha : ((turn u v + turn v w + turn w u : ℝ) : Angle)=0 := by
    rw [Angle.coe_add,Angle.coe_add,turn_class hu hv,turn_class hv hw,turn_class hw hu]
    abel
  obtain ⟨n,hn⟩ := Angle.coe_eq_zero_iff.mp ha
  rw [zsmul_eq_mul] at hn
  have hl : 0 < (n:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (n:ℝ)*(2*π)) (by positivity)
  have hr : (n:ℝ) < 2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*π by positivity)
    linarith [pi_pos]
  have ht : (0:ℤ) < n := by exact_mod_cast hl
  have hs : n < 2 := by exact_mod_cast hr
  rw [show n=1 by omega,Int.cast_one] at hn
  unfold corner
  linarith

/-- A counterclockwise triangle based at the origin. The edge u is
opposite a largest angle. The two other edges can occur in either order. -/
structure Tri where
  u : ℂ
  v : ℂ
  w : ℂ
  close : u+v+w=0
  pos : 0 < det u v
  su : 2 ≤ ‖u‖
  sv : 2 ≤ ‖v‖
  sw : 2 ≤ ‖w‖
  xy : corner w u ≤ corner v w
  xz : corner u v ≤ corner v w

namespace Tri
variable (t : Tri)

def X := corner t.v t.w
def Y := corner t.w t.u
def Z := corner t.u t.v
def D := ‖t.u‖*‖t.v‖*‖t.w‖ / det t.u t.v

theorem posvw : 0 < det t.v t.w := by rw [(det_cycle t.close).1]; exact t.pos
theorem poswu : 0 < det t.w t.u := by rw [(det_cycle t.close).2]; exact t.pos
theorem dpos : 0 < t.D := by
  exact div_pos (mul_pos (mul_pos (by linarith [t.su]) (by linarith [t.sv]))
    (by linarith [t.sw])) t.pos

theorem sine_law :
    t.D*sin t.X=‖t.u‖ ∧ t.D*sin t.Y=‖t.v‖ ∧ t.D*sin t.Z=‖t.w‖ := by
  have hd := t.pos.ne'
  have hx := det_sine t.v t.w
  have hy := det_sine t.w t.u
  have hz := det_sine t.u t.v
  rw [(det_cycle t.close).1] at hx
  rw [(det_cycle t.close).2] at hy
  unfold D X Y Z
  refine ⟨?_,?_,?_⟩
  · field_simp
    linear_combination ‖t.u‖ * hx
  · field_simp
    linear_combination ‖t.v‖ * hy
  · field_simp
    linear_combination ‖t.w‖ * hz

theorem sum : t.X + t.Y + t.Z = π := by
  unfold X Y Z
  linarith [corner_sum t.close t.pos]

def face : Face where
  x := t.X
  y := max t.Y t.Z
  z := min t.Y t.Z
  diam := t.D
  xy := max_le t.xy t.xz
  yz := (min_le_left _ _).trans (le_max_left _ _)
  hz := lt_min (corner_pos t.poswu) (corner_pos t.pos)
  sum := by rcases le_total t.Y t.Z with h|h
            · rw [min_eq_left h,max_eq_right h]; linarith [t.sum]
            · rw [min_eq_right h,max_eq_left h,t.sum]
  hd := t.dpos
  short := by
    rcases le_total t.Y t.Z with h|h
    · rw [min_eq_left h,t.sine_law.2.1]; exact t.sv
    rw [min_eq_right h,t.sine_law.2.2]; exact t.sw

def tile : Tile := ⟨t.face,scale*t.u.arg,decide (t.Y ≤ t.Z)⟩

theorem lengths :
    t.face.a = ‖t.u‖ ∧
    (if t.tile.flip then t.face.c else t.face.b) = ‖t.v‖ ∧
    (if t.tile.flip then t.face.b else t.face.c) = ‖t.w‖ := by
  refine ⟨t.sine_law.1,?_⟩
  by_cases h : t.Y ≤ t.Z
  · simp [tile,face,Face.c,Face.b,h,t.sine_law.2.1,t.sine_law.2.2]
  simp [tile,face,Face.c,Face.b,h,max_eq_left (le_of_not_ge h),min_eq_right (le_of_not_ge h),
    t.sine_law.2.1,t.sine_law.2.2]

theorem bc : t.face.b*t.face.c = ‖t.v‖*‖t.w‖ := by
  rw [← t.lengths.2.1,← t.lengths.2.2]
  split <;> ring

theorem area : t.face.area=det t.u t.v / 2 := by
  rw [Face.area,t.bc]
  change ‖t.v‖*‖t.w‖/2 * sin (corner t.v t.w) = _
  linarith [det_sine t.v t.w,(det_cycle t.close).1]

theorem sharp :
    t.face.Equi ↔ ‖t.u‖=2 ∧ ‖t.v‖=2 ∧ ‖t.w‖=2 := by
  constructor
  · intro h
    rw [← t.lengths.1,← t.lengths.2.1,← t.lengths.2.2,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
    simp
  rintro ⟨hu,hv,hw⟩
  have he : t.face.a=2 ∧ t.face.b=2 ∧ t.face.c=2 := by
    have hh := t.lengths
    rw [hu,hv,hw] at hh
    split at hh <;> tauto
  obtain ⟨ha,hb,hc⟩ := he
  have hx : t.face.x=π/3 := by
    have h := t.face.coslaw
    rw [ha,hb,hc] at h
    apply injOn_cos ⟨t.face.xpos.le,t.face.xpi.le⟩ ⟨by positivity,by linarith [pi_pos]⟩
    rw [cos_pi_div_three]
    linarith
  have h1 := t.face.xy
  have h2 := t.face.yz
  have h3 := t.face.sum
  exact ⟨hx,by linarith,by linarith,ha,hb,hc⟩

theorem offsets :
    t.tile.u=1-scale*t.Z ∧ t.tile.v=scale*t.Y-1 := by
  by_cases h : t.Y ≤ t.Z
  · simp [Tile.u,Tile.v,tile,face,h]
  simp [Tile.u,Tile.v,tile,face,h,max_eq_left (le_of_not_ge h),min_eq_right (le_of_not_ge h)]

/-- Explicit headings with the second and third obtained by CCW turns. -/
theorem word : t.tile.word =
    [⟨scale*t.u.arg,‖t.u‖⟩,⟨scale*(t.u.arg + turn t.u t.v),‖t.v‖⟩,
    ⟨scale*(t.u.arg + turn t.u t.v + turn t.v t.w),‖t.w‖⟩] := by
  have hh : t.tile.h=scale*t.u.arg := rfl
  rw [Tile.word,hh,t.offsets.1,t.offsets.2]
  rw [show t.tile.f=t.face by rfl]
  rw [t.lengths.1,t.lengths.2.1,t.lengths.2.2]
  have ht := congrArg (scale * ·) t.sum
  simp only [List.cons.injEq,Ray.mk.injEq,and_true,true_and]
  unfold X Y Z corner at *
  constructor <;> linarith [scale_pi]

end Tri

theorem tri_rotate (u v w : ℂ) (hc : u+v+w=0) (hp : 0 < det u v)
    (hu : 2 ≤ ‖u‖) (hv : 2 ≤ ‖v‖) (hw : 2 ≤ ‖w‖) :
    ∃ t : Tri, [t.u,t.v,t.w]=[u,v,w] ∨ [t.u,t.v,t.w]=[v,w,u] ∨ [t.u,t.v,t.w]=[w,u,v] := by
  have h1 : 0 < det v w := by rw [(det_cycle hc).1]; exact hp
  have h2 : 0 < det w u := by rw [(det_cycle hc).2]; exact hp
  have ha : v+w+u=0 := by rw [add_comm,← add_assoc,hc]
  have hb : w+u+v=0 := by rw [add_assoc,add_comm,hc]
  rcases le_total (corner w u) (corner v w) with h|h
  · rcases le_total (corner u v) (corner v w) with g|g
    · exact ⟨⟨u,v,w,hc,hp,hu,hv,hw,h,g⟩,.inl rfl⟩
    exact ⟨⟨w,u,v,hb,h2,hw,hu,hv,g,h.trans g⟩,.inr (.inr rfl)⟩
  rcases le_total (corner u v) (corner w u) with g|g
  · exact ⟨⟨v,w,u,ha,h1,hv,hw,hu,g,h⟩,.inr (.inl rfl)⟩
  exact ⟨⟨w,u,v,hb,h2,hw,hu,hv,h.trans g,g⟩,.inr (.inr rfl)⟩

theorem from_points (p q r : ℂ) (h : 0 < det (q-p) (r-p))
    (hpq : 2 ≤ dist q p) (hqr : 2 ≤ dist r q) (hrp : 2 ≤ dist p r) :
    ∃ t : Tri, [t.u,t.v,t.w]=[q-p,r-q,p-r] ∨ [t.u,t.v,t.w]=[r-q,p-r,q-p] ∨
      [t.u,t.v,t.w]=[p-r,q-p,r-q] := by
  simp only [dist_eq_norm] at hpq hqr hrp
  have hh : det (q-p) (r-q) = det (q-p) (r-p) := by
    simp only [det,Complex.sub_re,Complex.sub_im]
    ring
  exact tri_rotate _ _ _ (by abel) (hh.symm ▸ h) hpq hqr hrp

end GroemerDisks.Plane
end

-- GroemerDisks.Assembly
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

def edge (z : ℂ) : Ray := ⟨scale*z.arg,‖z‖⟩
def matchesRay (z : ℂ) (a : Ray) := ∃ k : ℤ, a=(edge z).lift k

theorem edge_matches (z : ℂ) : matchesRay z (edge z) := ⟨0,by simp [Ray.lift,edge]⟩

theorem ray_of_angle {a : ℝ} {z : ℂ} (h : (a : Angle)=z.arg) :
    matchesRay z ⟨scale*a,‖z‖⟩ := by
  have ha : ((a-z.arg : ℝ) : Angle)=0 := by rw [Angle.coe_sub,h,sub_self]
  obtain ⟨k,hk⟩ := Angle.coe_eq_zero_iff.mp ha
  rw [zsmul_eq_mul] at hk
  refine ⟨k,?_⟩
  simp only [edge,Ray.lift,Ray.mk.injEq,and_true]
  rw [show a=z.arg+k*(2*π) by linarith]
  linarith [congrArg (· * (k:ℝ)) scale_pi]

theorem matchesRay.len {a : Ray} {z : ℂ} (h : matchesRay z a) : a.len=‖z‖ := by
  obtain ⟨k,rfl⟩ := h
  rfl

theorem matchesRay.full {a : Ray} {z : ℂ} (h : matchesRay z a) (i : ℤ) :
    matchesRay z (a.lift i) := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨k+i,?_⟩
  simp only [Ray.lift,Ray.mk.injEq,and_true,Int.cast_add]
  ring

theorem matchesRay.back {a : Ray} {z : ℂ} (h : matchesRay z a) (hz : z ≠ 0) :
    matchesRay (-z) a.back := by
  have e := ray_of_angle (a:=z.arg+π) (z:=-z) (by rw [Angle.coe_add,Complex.arg_neg_coe_angle hz])
  obtain ⟨k,rfl⟩ := h
  convert e.full k using 1
  simp only [Ray.back,edge,Ray.lift,Ray.mk.injEq,norm_neg,and_true]
  linarith [scale_pi]

def Tri.boundary (t : Tri) := [t.u,t.v,t.w]

theorem Tri.aligned (t : Tri) : List.Forall₂ matchesRay t.boundary t.tile.word := by
  rw [boundary,t.word]
  have hu : t.u ≠ 0 := norm_pos_iff.mp (by linarith [t.su])
  have hv : t.v ≠ 0 := norm_pos_iff.mp (by linarith [t.sv])
  have hw : t.w ≠ 0 := norm_pos_iff.mp (by linarith [t.sw])
  refine .cons (edge_matches _) (.cons (ray_of_angle ?_) (.cons (ray_of_angle ?_) .nil))
  · rw [Angle.coe_add,turn_class hu hv]; abel
  rw [Angle.coe_add,Angle.coe_add,turn_class hu hv,turn_class hv hw]
  abel

theorem change_head {fs r s w z} (p : Paved fs (r::w)) (hr : matchesRay z r)
    (hs : matchesRay z s) : Paved fs (s::w) := by
  obtain ⟨i,rfl⟩ := hr
  obtain ⟨j,rfl⟩ := hs
  have heq : ((edge z).lift i).lift (j-i)=(edge z).lift j := by
    simp only [Ray.lift,Ray.mk.injEq,and_true,Int.cast_sub]
    ring
  simpa only [heq] using Paved.lift (j-i) p

theorem change_rays {fs u a b} (ha : List.Forall₂ matchesRay u a)
    (hb : List.Forall₂ matchesRay u b) {v} (p : Paved fs (a++v)) : Paved fs (b++v) := by
  induction ha generalizing b v with
  | nil => cases hb; exact p
  | @cons z r u a h ha ih =>
    cases hb with
    | @cons _ s _ b h' hb =>
      have hp : Paved fs (s::(a++v)) := change_head p h h'
      have hq : Paved fs ((a++v)++[s]) := Paved.cycle (u:=[s]) hp
      have ht := ih hb (v:=v++[s]) (by rw [← List.append_assoc]; exact hq)
      rw [← List.append_assoc] at ht
      exact Paved.cycle (u:=b++v) (v:=[s]) ht

theorem rehead {fs u a b} (p : Paved fs a) (ha : List.Forall₂ matchesRay u a)
    (hb : List.Forall₂ matchesRay u b) : Paved fs b := by
  simpa using change_rays ha hb (v:=[]) (by simpa using p)

theorem edge_all (w : List ℂ) : List.Forall₂ matchesRay w (w.map edge) := by
  induction w with
  | nil => exact .nil
  | cons z l ih => exact .cons (edge_matches z) ih

/-- Boundary incidence in actual vectors. Equal vectors at unrelated
locations are allowed. All bounded faces are supplied by coordinates. -/
inductive Assembly : List Tri → List ℂ → Prop
  | empty : Assembly [] []
  | pair (z : ℂ) (h : 2 ≤ ‖z‖) : Assembly [] [z,-z]
  | cell (t : Tri) : Assembly [t] t.boundary
  | join {ts us a b} : Assembly ts a → Assembly us b → Assembly (ts++us) (a++b)
  | cycle {ts a b} : Assembly ts (a++b) → Assembly ts (b++a)
  | erase {ts w z} (h : z ≠ 0) : Assembly ts (z::(-z)::w) → Assembly ts w
  | order {ts us w} : Assembly ts w → ts.Perm us → Assembly us w

theorem Assembly.toPaved {ts w} (p : Assembly ts w) :
    Paved (ts.map Tri.tile) (w.map edge) := by
  induction p with
  | empty => exact .empty
  | pair z h =>
    have hz : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hr := edge_matches z
    exact rehead (.pair (edge z) h) (.cons hr (.cons (hr.back hz) .nil)) (edge_all _)
  | cell t => exact rehead (.cell t.tile) t.aligned (edge_all _)
  | join _ _ ih jh => rw [List.map_append,List.map_append]; exact .join ih jh
  | cycle _ ih => rw [List.map_append] at ih ⊢; exact .cycle ih
  | @erase ts w z hz _ ih =>
    have hr := edge_matches z
    exact .erase (rehead ih (edge_all _) (.cons hr (.cons (hr.back hz) (edge_all _))))
  | order _ perm ih => exact .order ih (perm.map Tri.tile)

/-- Shoelace sum from edge vectors, twice the signed area for a closed walk. -/
def twice : List ℂ → ℝ
  | [] => 0
  | a::l => det a l.sum + twice l

def perimeter (w : List ℂ) := (w.map fun z => ‖z‖).sum

theorem lengths_agree {w a} (h : List.Forall₂ matchesRay w a) :
    border a=perimeter w := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    simp only [border,perimeter,List.map_cons,List.sum_cons,h.len] at ih ⊢
    rw [ih]

theorem det_add (u v w : ℂ) : det u (v+w) = det u v + det u w ∧
    det (u+v) w = det u w + det v w := by
  simp only [det,Complex.add_re,Complex.add_im]
  constructor <;> ring

theorem twice_join (u v : List ℂ) :
    twice (u++v)=twice u+twice v+det u.sum v.sum := by
  induction u with
  | nil => simp [twice,det]
  | cons a l ih =>
    rw [List.cons_append,twice,List.sum_append,(det_add _ _ _).1,ih,twice,List.sum_cons,
        (det_add _ _ _).2]
    ring

theorem twice_cycle (u v : List ℂ) (h : (u++v).sum=0) : twice (u++v)=twice (v++u) := by
  rw [List.sum_append] at h
  rw [twice_join,twice_join,← neg_eq_iff_add_eq_zero.mpr h]
  simp only [det,Complex.neg_re,Complex.neg_im]
  ring

theorem Tri.twice_boundary (t : Tri) : twice t.boundary=det t.u t.v := by
  have h : t.w= -(t.u+t.v) := by rw [← neg_eq_iff_add_eq_zero.mpr t.close]
  simp [boundary,twice,h,det]
  ring

def areas (ts : List Tri) := areaSum (ts.map Tri.face)

theorem Assembly.area {ts w} (p : Assembly ts w) :
    w.sum=0 ∧ twice w = 2*areas ts := by
  induction p with
  | empty => simp [twice,areas,areaSum]
  | pair z h => simp [twice,areas,areaSum,det]; ring
  | cell t =>
    constructor
    · simpa [Tri.boundary,← add_assoc] using t.close
    rw [t.twice_boundary]
    simp [areas,areaSum,t.area]
    ring
  | join _ _ ih jh =>
    rw [List.sum_append,twice_join,ih.1,jh.1,ih.2,jh.2]
    simp [det,areas,areaSum,mul_add]
  | @cycle ts a b _ ih =>
    rw [← twice_cycle a b ih.1]
    exact ⟨by simpa [add_comm,List.sum_append] using ih.1,ih.2⟩
  | @erase ts w z _ _ ih =>
    have h : w.sum=0 := by simpa only [List.sum_cons,← add_assoc,add_neg_cancel,zero_add] using ih.1
    refine ⟨h,?_⟩
    have hh := ih.2
    simp [twice,h,det] at hh
    linarith
  | order _ perm ih =>
    unfold areas areaSum
    rw [← ((perm.map Tri.face).map Face.area).sum_eq]
    exact ih

/-- Polygon edge differences from a given start. Returning to the start
is optional. The identity includes the translation term for open chains. -/
def steps (p : ℂ) : List ℂ → List ℂ
  | [] => []
  | q::l => (q-p)::steps q l

def shoelace (p : ℂ) : List ℂ → ℝ
  | [] => 0
  | q::l => det p q + shoelace q l

theorem shoelace_open (p : ℂ) (ps : List ℂ) :
    shoelace p ps = twice (steps p ps) + det p (steps p ps).sum := by
  induction ps generalizing p with
  | nil => simp [shoelace,twice,steps,det]
  | cons q qs ih =>
    rw [shoelace,ih,steps,twice,List.sum_cons]
    simp only [det,Complex.add_re,Complex.add_im,Complex.sub_im,Complex.sub_re]
    ring

theorem shoelace_closed {p : ℂ} {ps : List ℂ} (h : (steps p ps).sum=0) :
    shoelace p ps=twice (steps p ps) := by
  rw [shoelace_open,h]
  simp [det]

end GroemerDisks.Plane
end

-- GroemerDisks.Snip
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Remove a triangle along an exposed edge. Each step acts on actual
vectors. No bound on the total negative turn is supplied. -/

inductive Snip : List ℂ → List Tri → List ℂ → Prop
  | done (w : List ℂ) : Snip w [] w
  | rotate {u v l ts w} : Snip (v::(l++[u])) ts w → Snip (u::v::l) ts w
  | pop {v l ts w} (t : Tri) (hx : π/2 ≤ t.X) :
      Snip ((-t.w)::(-t.v)::v::l) ts w → Snip (t.u::v::l) (t::ts) w

theorem Tri.reverse_base (t : Tri) {a : Ray} (h : matchesRay t.u a) :
    matchesRay (-t.w) ⟨a.h+scale*t.Y,‖-t.w‖⟩ ∧
    matchesRay (-t.v) ⟨a.h-scale*t.Z,‖-t.v‖⟩ := by
  have hu : t.u ≠ 0 := norm_pos_iff.mp (by linarith [t.su])
  have hv : t.v ≠ 0 := norm_pos_iff.mp (by linarith [t.sv])
  have hw : t.w ≠ 0 := norm_pos_iff.mp (by linarith [t.sw])
  have h1 := ray_of_angle (a:=t.u.arg+t.Y) (z:=-t.w) (by
    rw [Y,corner,Angle.coe_add,Angle.coe_sub,turn_class hw hu,Complex.arg_neg_coe_angle hw]
    abel)
  have h2 := ray_of_angle (a:=t.u.arg-t.Z) (z:=-t.v) (by
    rw [Z,corner,Angle.coe_sub,Angle.coe_sub,turn_class hu hv,Complex.arg_neg_coe_angle hv]
    rw [sub_sub_eq_add_sub,Angle.sub_coe_pi_eq_add_coe_pi]
    abel)
  obtain ⟨k,rfl⟩ := h
  constructor
  · convert h1.full k using 1; simp only [edge,Ray.lift,Ray.mk.injEq,and_true]; ring
  convert h2.full k using 1; simp only [edge,Ray.lift,Ray.mk.injEq,and_true]; ring

theorem Tri.stretch (t : Tri) : t.face.stretch=‖t.v‖+‖t.w‖-‖t.u‖ := by
  rw [← t.lengths.1,← t.lengths.2.1,← t.lengths.2.2,Face.stretch]
  split <;> ring

theorem Tri.remove (t : Tri) (l : List ℂ) :
    twice (t.u::l) = twice ((-t.w)::(-t.v)::l) + 2*t.face.area ∧
    perimeter ((-t.w)::(-t.v)::l) = perimeter (t.u::l) + t.face.stretch := by
  constructor
  · have hw : t.w= -(t.u+t.v) := by rw [← neg_eq_iff_add_eq_zero.mpr t.close]
    rw [t.area,hw]
    simp only [twice,List.sum_cons,det,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im]
    ring
  rw [t.stretch]
  simp only [perimeter,List.map_cons,List.sum_cons,norm_neg]
  ring

theorem Snip.account {u ts w} (h : Snip u ts w) (hw : w.sum=0) :
    u.sum=w.sum ∧ twice u=twice w+2*areas ts ∧
    perimeter u=perimeter w-stretchSum (ts.map Tri.face) := by
  induction h with
  | done w => simp [areas,areaSum,stretchSum]
  | @rotate a b l ts w _ ih =>
    specialize ih hw
    have hc : ([a]++(b::l)).sum=0 := by
      rw [List.sum_append,add_comm,← List.sum_append]
      exact ih.1.trans hw
    refine ⟨hc.trans hw.symm, (twice_cycle [a] (b::l) hc).trans ih.2.1,?_⟩
    rw [← ih.2.2]
    simp [perimeter]
    ring
  | @pop v l ts w t hx _ ih =>
    specialize ih hw
    obtain ⟨h1,h2⟩ := t.remove (v::l)
    refine ⟨?_,?_,?_⟩
    · rw [← ih.1]
      simp only [List.sum_cons]
      have hu : t.u= -t.w + -t.v := by
        rw [← neg_eq_iff_add_eq_zero.mpr t.close]; abel
      rw [hu]; abel
    · rw [h1,ih.2.1]
      simp only [areas,areaSum,List.map_cons,List.sum_cons]
      ring
    rw [ih.2.2] at h2
    simp only [stretchSum,List.map_cons,List.sum_cons] at h2 ⊢
    linarith

def lastHeading (x : ℝ) : List ℝ → ℝ
  | [] => x
  | y::l => lastHeading y l

theorem turns_concat (x : ℝ) (l l' : List ℝ) :
    turnsFrom x (l++l') = turnsFrom x l ++ turnsFrom (lastHeading x l) l' := by
  induction l generalizing x with
  | nil => simp [turnsFrom,lastHeading]
  | cons a l ih => simp only [List.cons_append,turnsFrom,lastHeading,ih]

theorem rotate_exterior (r s : Ray) (l : List Ray) :
    (exterior r (s::l)).Perm (exterior s (l++[r.lift 1])) := by
  have hh : (r.lift 1).h=r.h+6 := by simp [Ray.lift]
  have hd : s.h+6-(r.h+6)=s.h-r.h := by ring
  simp only [exterior,chain,List.map_cons,List.map_append,List.map_nil,List.cons_append,
    List.nil_append,turnsFrom,hh,List.append_assoc]
  rw [turns_concat,turns_concat s.h (l.map Ray.h)]
  simp only [turnsFrom,hd]
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    List.perm_append_comm (l₁:=[s.h-r.h])
      (l₂:=turnsFrom s.h (l.map Ray.h)++[r.h+6-lastHeading s.h (l.map Ray.h)])

theorem face_cut {l : List ℝ} {ds : List Face} {x y : ℝ} (t : Tri)
    (hx : π/2 ≤ t.X) (h : Cuts ds (x::y::l)) :
    Cuts (t.face::ds) ((x+scale*t.Y)::(y+scale*t.Z)::(scale*(t.X-π))::l) := by
  rcases le_total t.Y t.Z with hl|hl
  · have hh := Cuts.step t.face hx (Cuts.perm h (List.Perm.swap y x l))
    have h1 : t.face.y=t.Z := max_eq_right hl
    have h2 : t.face.z=t.Y := min_eq_left hl
    rw [h1,h2] at hh
    exact .perm hh (List.Perm.swap _ _ _)
  have hh := Cuts.step t.face hx h
  have h1 : t.face.y=t.Y := max_eq_left hl
  have h2 : t.face.z=t.Z := min_eq_right hl
  rw [h1,h2] at hh
  exact hh

def firstLeg (t : Tri) (a : Ray) : Ray := ⟨a.h+scale*t.Y,‖-t.w‖⟩
def secondLeg (t : Tri) (a : Ray) : Ray := ⟨a.h-scale*t.Z,‖-t.v‖⟩

theorem snip_exterior (a b : Ray) (l : List Ray) {ds} (t : Tri) (hx : π/2 ≤ t.X)
    (h : Cuts ds (exterior a (b::l))) :
    Cuts (t.face::ds) (exterior (firstLeg t a) (secondLeg t a::b::l)) := by
  let m := turnsFrom b.h (l.map Ray.h)
  let z := lastHeading b.h (l.map Ray.h)
  let x := a.h+6-z
  let y := b.h-a.h
  have ho : exterior a (b::l) = y::(m++[x]) := by
    simp only [exterior,chain,List.map_cons,List.cons_append,turnsFrom,turns_concat]
    rfl
  have hn : exterior (firstLeg t a) (secondLeg t a::b::l) =
      (scale*(t.X-π))::(y+scale*t.Z)::(m++[x+scale*t.Y]) := by
    have hv : a.h-scale*t.Z-(a.h+scale*t.Y)=scale*(t.X-π) := by
      linarith [congrArg (scale * ·) t.sum]
    have hw : b.h-(a.h-scale*t.Z)=y+scale*t.Z := by unfold y; ring
    have hu : a.h+scale*t.Y+6-z=x+scale*t.Y := by unfold x; ring
    simp only [exterior,chain,List.map_cons,List.cons_append,turnsFrom,firstLeg,secondLeg,
      turns_concat,hv,hw]
    change _::_::(m++[a.h+scale*t.Y+6-z])=_
    rw [hu]
  rw [ho] at h
  rw [hn]
  have he : Cuts ds (x::y::m) := .perm h (List.perm_append_comm (l₁:=y::m) (l₂:=[x]))
  apply Cuts.perm (face_cut t hx he)
  have hh := List.perm_append_comm (l₁:=[x+scale*t.Y]) (l₂:=(y+scale*t.Z)::(scale*(t.X-π))::m)
  exact hh.trans (List.Perm.swap _ _ _)

def Lifted (w : List ℂ) (ds : List Face) : Prop :=
  ∃ a l, List.Forall₂ matchesRay w (a::l) ∧ Cuts ds (exterior a l)

private theorem append_match {l s z a} (h : List.Forall₂ matchesRay l s)
    (ha : matchesRay z a) : List.Forall₂ matchesRay (l++[z]) (s++[a]) := by
  induction h with
  | nil => exact .cons ha .nil
  | cons hr _ ih => exact .cons hr ih

theorem Snip.lifted {u ts w} (h : Snip u ts w) {ds} (hu : Lifted u ds) :
    Lifted w (ts.reverse.map Tri.face ++ ds) := by
  induction h generalizing ds with
  | done => simpa using hu
  | @rotate a b l ts w _ ih =>
    apply ih
    obtain ⟨r,rs,ha,hc⟩ := hu
    cases ha with
    | cons hr hrest =>
      cases hrest with
      | @cons _ s _ ss hs ht =>
        exact ⟨s,ss++[r.lift 1],.cons hs (append_match ht (hr.full 1)),
          .perm hc (rotate_exterior r s ss)⟩
  | @pop b l ts w t hx _ ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.cons_append,List.nil_append]
    apply ih
    obtain ⟨r,rs,ha,hc⟩ := hu
    cases ha with
    | cons hr hrest =>
      cases hrest with
      | @cons _ s _ ss hs ht =>
        exact ⟨firstLeg t r,secondLeg t r::s::ss,
          .cons (t.reverse_base hr).1 (.cons (t.reverse_base hr).2 (.cons hs ht)),
          snip_exterior r s ss t hx hc⟩

/-- An initially convex chain using the principal arguments, cut after
the branch line. Cyclic rotation afterward is allowed by Snip. -/
def Sorted (w : List ℂ) := w ≠ [] ∧ (w.map Complex.arg).Pairwise (· ≤ ·)

theorem positive_differences (x : ℝ) (l : List ℝ) (h : (x::l).Pairwise (· ≤ ·)) :
    ∀ y ∈ turnsFrom x l, 0 ≤ y := by
  induction l generalizing x with
  | nil => simp [turnsFrom]
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [turnsFrom]
    intro y hy
    rcases List.mem_cons.mp hy with rfl|he
    · exact sub_nonneg.mpr (h.1 a (by simp))
    exact ih _ h.2 y he

theorem Sorted.lifted {w} (h : Sorted w) : Lifted w [] := by
  obtain ⟨hne,hs⟩ := h
  cases w with
  | nil => contradiction
  | cons z w =>
    refine ⟨edge z,w.map edge,edge_all (z::w),.start _ ?_⟩
    apply positive_differences
    have hm : (edge z).h::(w.map edge).map Ray.h =
        ((z::w).map Complex.arg).map (fun a => scale*a) := by
      simp [edge,Function.comp_def]
    unfold chain
    rw [← List.cons_append,hm,List.pairwise_append]
    refine ⟨?_,by simp,?_⟩
    · rw [List.pairwise_map]
      exact hs.imp (fun h' => mul_le_mul_of_nonneg_left h' scale_pos.le)
    intro a ha b hb
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_singleton] at hb
    rw [hb]
    change scale*q.arg ≤ scale*z.arg + 6
    linarith [scale_pi,mul_lt_mul_of_pos_left (Complex.arg_lt_arg_add_two_pi q z) scale_pos]

end GroemerDisks.Plane
end

-- GroemerDisks.Dual
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Empty circumdisk tests in coordinates give the paired-cotangent
hypothesis. The circumcenter uses the initial vertex of a side as origin. -/

def dot (u v : ℂ) := u.re*v.re+u.im*v.im

theorem dot_cosine (u v : ℂ) : ‖u‖*‖v‖*cos (corner u v) = -dot u v := by
  have h := Complex.norm_mul_cos_arg (conj u * v)
  rw [norm_mul,Complex.norm_conj] at h
  rw [corner,cos_pi_sub,turn,mul_neg,h]
  simp [Complex.mul_re,dot]

theorem dot_norm (u : ℂ) : dot u u=‖u‖^2 := by
  rw [Complex.sq_norm]
  rfl

def test (c u : ℂ) := dot u u - 2*dot c u

theorem test_dist (c u : ℂ) : test c u = dist c u^2 - ‖c‖^2 := by
  rw [dist_eq_norm,← dot_norm,← dot_norm]
  simp only [test,dot,Complex.sub_re,Complex.sub_im]
  ring

structure Facet where
  u : ℂ
  v : ℂ
  w : ℂ
  close : u+v+w=0
  pos : 0 < det u v

namespace Facet
variable (a b : Facet)
def pair : Side := (‖a.u‖,corner a.v a.w)
def exposed := 0 ≤ -dot a.v a.w
def neighbors := b.u= -a.u ∧ ∃ c : ℂ, dist c a.u = ‖c‖ ∧ dist c (-a.w) = ‖c‖ ∧
    ‖c‖ ≤ dist c b.v

theorem positive : 0 < det a.v a.w := by rw [(det_cycle a.close).1]; exact a.pos

theorem bounds : 0 < corner a.v a.w ∧ corner a.v a.w < π :=
  ⟨corner_pos a.positive,by unfold corner; linarith [(turn_bounds a.positive).1]⟩

theorem prodpos : 0 < ‖a.v‖ * ‖a.w‖ := by
  apply mul_pos <;> rw [norm_pos_iff] <;> have h := a.positive <;> intro he <;>
    rw [he] at h <;> simp [det] at h

theorem edge_acute (h : a.exposed) : corner a.v a.w ≤ π/2 := by
  by_contra! hh
  have hc := cos_lt_cos_of_nonneg_of_le_pi (by positivity) a.bounds.2.le hh
  rw [cos_pi_div_two] at hc
  have ha := mul_neg_of_pos_of_neg a.prodpos hc
  rw [dot_cosine] at ha
  exact (not_lt.mpr h) ha

theorem circle_sign (h : a.neighbors b) :
    0 ≤ (-dot a.v a.w)*det b.v b.w+(-dot b.v b.w)*det a.v a.w := by
  obtain ⟨hb,c,h1,h2,h3⟩ := h
  have hx : test c a.u=0 := by rw [test_dist,h1,sub_self]
  have hy : test c (-a.w)=0 := by rw [test_dist,h2,sub_self]
  have hz : 0 ≤ test c b.v := by
    rw [test_dist]
    nlinarith [norm_nonneg c]
  have hv : a.v= -a.u - a.w := by
    have hs := a.close
    rw [add_assoc,← neg_eq_iff_add_eq_zero] at hs
    rw [hs]; abel
  have hw : b.w=a.u-b.v := by
    have hs := b.close
    rw [hb,← neg_eq_iff_add_eq_zero] at hs
    rw [← hs]; abel
  have id : (-dot a.v a.w)*det b.v b.w+(-dot b.v b.w)*det a.v a.w =
      test c b.v*det a.v a.w + test c (-a.w)*det b.v b.w +
        test c a.u * det b.v a.w := by
    rw [hv,hw]
    simp only [test,dot,det,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
    ring
  rw [id,hx,hy,zero_mul,zero_mul,add_zero,add_zero]
  exact mul_nonneg hz a.positive.le

theorem supplementary (h : a.neighbors b) : corner a.v a.w + corner b.v b.w ≤ π := by
  have hh : 0 ≤ sin (corner a.v a.w + corner b.v b.w) := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos a.prodpos b.prodpos)
    rw [sin_add]
    have he : (sin (corner a.v a.w)*cos (corner b.v b.w) +
        cos (corner a.v a.w)*sin (corner b.v b.w)) * (‖a.v‖*‖a.w‖*(‖b.v‖*‖b.w‖)) =
        (‖a.v‖*‖a.w‖*cos (corner a.v a.w))*(‖b.v‖*‖b.w‖*sin (corner b.v b.w)) +
        (‖b.v‖*‖b.w‖*cos (corner b.v b.w))*(‖a.v‖*‖a.w‖*sin (corner a.v a.w)) := by ring
    rw [mul_comm,he,dot_cosine,dot_cosine,det_sine,det_sine]
    exact a.circle_sign b h
  by_contra! hr
  have hg := sin_pos_of_pos_of_lt_pi
    (show 0 < (corner a.v a.w + corner b.v b.w)-π by linarith)
    (by linarith [a.bounds.2,b.bounds.2])
  rw [sin_sub_pi] at hg
  linarith

end Facet

def Tri.facets (t : Tri) : List Facet :=
  [⟨t.u,t.v,t.w,t.close,t.pos⟩,
   ⟨t.v,t.w,t.u,by rw [add_comm,← add_assoc,t.close],t.posvw⟩,
   ⟨t.w,t.u,t.v,by rw [add_assoc,add_comm,t.close],t.poswu⟩]

theorem Tri.sides_perm (t : Tri) : (t.facets.map Facet.pair).Perm t.face.sides := by
  have hx : t.face.x=t.X := rfl
  have hf : t.face.a=‖t.u‖ := t.lengths.1
  have h : t.facets.map Facet.pair = [(‖t.u‖,t.X),(‖t.v‖,t.Y),(‖t.w‖,t.Z)] := rfl
  rw [h,Face.sides,hx,hf,← t.lengths.2.1,← t.lengths.2.2]
  apply List.Perm.cons
  by_cases hh : t.Y ≤ t.Z
  · have he : t.face.y=t.Z := max_eq_right hh
    have hk : t.face.z=t.Y := min_eq_left hh
    have ht : t.tile.flip = true := by simp [tile,hh]
    simp only [ht,he,hk,↓reduceIte]
    exact .swap _ _ _
  have he : t.face.y=t.Y := max_eq_left (le_of_not_ge hh)
  have hk : t.face.z=t.Z := min_eq_right (le_of_not_ge hh)
  have ht : t.tile.flip = false := by simp [tile,hh]
  simp [ht,he,hk]

inductive Dual : List Facet → Prop
  | nil : Dual []
  | border {a : Facet} {ps} : a.exposed → Dual ps → Dual (a::ps)
  | across {a b : Facet} {ps} : a.neighbors b → Dual ps → Dual (a::b::ps)

theorem Dual.group {ps} (p : Dual ps) : EdgeGroups (ps.map Facet.pair) := by
  induction p with
  | nil => exact .empty
  | @border a _ h _ ih => exact .border a.bounds.1 (a.edge_acute h) ih
  | @across a b _ h _ ih =>
    have hb : ‖b.u‖=‖a.u‖ := by rw [h.1,norm_neg]
    simp only [List.map_cons,Facet.pair,hb]
    exact .inner a.bounds.1 b.bounds.1 (a.supplementary b h) ih

def LocalTest (ts : List Tri) := ∃ ps, Dual ps ∧ (ts.flatMap Tri.facets).Perm ps

theorem side_perm (ts : List Tri) :
    ((ts.flatMap Tri.facets).map Facet.pair).Perm ((ts.map Tri.face).flatMap Face.sides) := by
  induction ts with
  | nil => exact .nil
  | cons a ts ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_cons]
    exact a.sides_perm.append ih

theorem LocalTest.paired {ts} (h : LocalTest ts) : Paired (ts.map Tri.face) := by
  obtain ⟨ps,hp,he⟩ := h
  exact ⟨_,hp.group,(side_perm ts).symm.trans (he.map Facet.pair)⟩

end GroemerDisks.Plane
end

-- GroemerDisks.Census
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Recover face and perimeter counts from a census of angle sectors.
A fan is a cyclic list of lifted headings. All that matters for summation
is that the last turn returns to the first heading plus a full turn. -/

structure Fan where
  start : ℝ
  rest : List ℝ

def Fan.sectors (a : Fan) := turnsFrom a.start (a.rest++[a.start+2*π])
def Fan.gaps (a : Fan) := a.sectors.map (fun x => π+x)

theorem telescopes (x y : ℝ) (l : List ℝ) :
    (turnsFrom x (l++[y])).sum=y-x := by
  induction l generalizing x with
  | nil => simp [turnsFrom]
  | cons a l ih =>
    rw [List.cons_append,turnsFrom,List.sum_cons,ih]
    ring

theorem Fan.total (a : Fan) : a.sectors.sum=2*π := by rw [sectors,telescopes]; ring

theorem Fan.gap_sum (a : Fan) : a.gaps.sum=(a.gaps.length+2:ℝ)*π := by
  have he (l : List ℝ) :
      (l.map (fun x => π+x)).sum=(l.length:ℝ)*π+l.sum := by
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
      ring
  rw [gaps,he,List.length_map,a.total]
  ring

def angles (f : Face) : List ℝ := [f.x,f.y,f.z]
def full (n : ℕ) (ss : List ℝ) : Prop := ∃ fans : List Fan, fans.length=n ∧
    ss.Perm (fans.flatMap Fan.sectors)

theorem full.total {n ss} (h : full n ss) : ss.sum=2*π*n := by
  obtain ⟨fs,rfl,hf⟩ := h
  rw [hf.sum_eq]
  clear hf
  induction fs with
  | nil => simp
  | cons a fs ih =>
    rw [List.flatMap_cons,List.sum_append,a.total,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem total_angles (fs : List Face) : (fs.flatMap angles).sum=fs.length*π := by
  induction fs with
  | nil => simp
  | cons a fs ih =>
    rw [List.flatMap_cons,List.sum_append,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    simp only [angles,List.sum_cons,List.sum_nil]
    linarith [a.sum]

/-- The b exterior gaps come from differences of successive lifted
headings plus π. For a repeated vertex include each separate gap in its fan.
An isolated vertex is accounted for separately. -/
structure Census (n b e : ℕ) (fs : List Face) : Prop where
  fans : ∃ a : Fan, a.gaps.length=b ∧ full n (fs.flatMap angles ++ a.gaps)
  sides : 3*fs.length+b=2*e

theorem Census.euler {n b e fs} (c : Census n b e fs) :
    fs.length+b+2=2*n ∧ e+b+3=3*n := by
  obtain ⟨a,hb,h⟩ := c.fans
  have hh := h.total
  rw [List.sum_append,total_angles,a.gap_sum,hb] at hh
  have he : (fs.length:ℝ)+b+2=2*n := by
    apply mul_right_cancel₀ pi_pos.ne'
    linarith
  have hz : fs.length+b+2=2*n := by exact_mod_cast he
  exact ⟨hz,by have := c.sides; omega⟩

def selected (a : Mark) : List ℝ :=
    (if a.p then [a.f.x] else []) ++
    (if a.q then [a.f.y] else []) ++
    (if a.r then [a.f.z] else [])

theorem selected_sum (a : Mark) : (selected a).sum=a.ang := by
  rcases a with ⟨f,p,q,r⟩
  cases p <;> cases q <;> cases r <;> simp [selected,Mark.ang,add_assoc]

theorem selected_count (a : Mark) : (selected a).length=a.count := by
  rcases a with ⟨f,p,q,r⟩
  cases p <;> cases q <;> cases r <;> simp [selected,Mark.count]

def inside (ms : List Mark) (fs : List Face) := ms.flatMap selected ++ fs.flatMap angles

theorem inside_count (ms : List Mark) (fs : List Face) :
    (inside ms fs).length=degree ms+3*fs.length := by
  have h1 : (ms.flatMap selected).length=degree ms := by
    induction ms with
    | nil => simp [degree]
    | cons a ms ih =>
      rw [List.flatMap_cons,List.length_append,selected_count,ih]
      simp [degree]
  have h2 : (fs.flatMap angles).length=3*fs.length := by
    induction fs with
    | nil => simp
    | cons a fs ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp [angles]; omega
  rw [inside,List.length_append,h1,h2]

theorem inside_turns {ms fs n} (h : full n (inside ms fs)) :
    turns ms+fs.length*π=2*π*n := by
  have ht : (ms.flatMap selected).sum=turns ms := by
    clear h
    induction ms with
    | nil => simp [turns]
    | cons a ms ih =>
      rw [List.flatMap_cons,List.sum_append,selected_sum,ih]
      simp [turns]
  rw [← h.total,inside,List.sum_append,total_angles,ht]

/-- Raw incidence of a boundary layer. There are s boundary vertices and
m others. Among E edges, e are internal, cross run between the two sets,
and rim join two boundary vertices, including chords. -/
structure Split (s m b E e : ℕ) (ms : List Mark) (fs : List Face) : Prop where
  outer : s ≤ b
  fans : full m (inside ms fs)
  edges : ∃ cross rim : ℕ, E=e+cross+rim ∧ (inside ms fs).length=2*e+cross ∧
    s ≤ rim+1 ∧ (s=b → b ≤ rim)

theorem Split.peel_cost {s m b E e c ms fs}
    (h : Split s m b E e ms fs) (ho : E+b+3=3*(s+m)) (hi : e+c+3=3*m) :
    c+6 ≤ b+posCurv m fs.length ms := by
  obtain ⟨x,y,h1,h2,h3,h4⟩ := h.edges
  rw [inside_count] at h2
  have hs := h.outer
  unfold posCurv
  by_cases he : s=b
  · specialize h4 he
    omega
  omega

/-- The final Boolean marks a connected node. Siblings use three
virtual exterior edges per join, preserving the edge identity. -/
inductive Rings : ℕ → ℕ → ℕ → List Face → Bool → Prop
  | point : Rings 1 0 0 [] true
  | outer {s b E fs} : s ≤ b → Census s b E fs → Rings s b E fs true
  | join {m n b c E e fs gs u v} : Rings n b E fs u → Rings m c e gs v →
      Rings (n+m) (b+c+3) (E+e) (fs++gs) false
  | peel {s m b E e c ms fs u} : Rings m c e fs u → Split s m b E e ms fs →
      Census (s+m) b E (ms.map Mark.f++fs) → Rings (s+m) b E (ms.map Mark.f++fs) true

theorem Rings.data {n b E fs u} (h : Rings n b E fs u) :
    E+b+3=3*n ∧ (u=true → fs.length+b+2=2*n) ∧ ∃ r, Peels n b r fs := by
  induction h with
  | point => exact ⟨by decide,by simp,0,.point⟩
  | outer hs hc => exact ⟨hc.euler.2,fun _ => hc.euler.1,0,.outside hs⟩
  | join _ _ ih jh =>
    obtain ⟨he,_,r,hr⟩ := ih
    obtain ⟨hf,_,t,ht⟩ := jh
    exact ⟨by omega,by simp,r+t,.join hr ht⟩
  | @peel s m b E e c ms fs u _ hd hc ih =>
    obtain ⟨he,_,r,hr⟩ := ih
    exact ⟨hc.euler.2,fun _ => hc.euler.1,_,.peel ms hr hd.outer
      (inside_turns hd.fans) (hd.peel_cost hc.euler.2 he)⟩

end GroemerDisks.Plane
end

-- GroemerDisks.Coordinates
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Euclidean boundary theorem. The input is a sorted list of actual
complex edge vectors, a cutting history, and a triangulation with locally
empty circumdisks and a census of fans. The objective is computed from
the outer word. -/

structure Drawing (n : ℕ) (w : List ℂ) where
  kept : List Tri
  cut : List Tri
  out : List ℂ
  edges : ℕ
  sorted : Sorted w
  history : Snip w cut out
  joined : Assembly kept out
  circles : LocalTest kept
  rings : Rings n out.length edges (kept.map Tri.face) true

def unitTriangle (a : Tri) := ‖a.u‖=2 ∧ ‖a.v‖=2 ∧ ‖a.w‖=2
def cost (w : List ℂ) := twice w/2 + perimeter w

namespace Drawing
variable {n : ℕ} {w : List ℂ} (d : Drawing n w)

/-- In a realization the untrimmed triangles are all equilateral with
edge length two. The perimeter condition covers a collinear chain too. -/
def optimal (p : ℕ) := d.cut=[] ∧ w.length=p ∧ perimeter w=2*(p:ℝ) ∧
  ∀ t ∈ d.kept, unitTriangle t

theorem closed (d : Drawing n w) : w.sum=0 :=
  (d.history.account d.joined.area.1).1.trans d.joined.area.1

theorem same_length {u v} (h : Snip u [] v) : u.length=v.length := by
  generalize hs : ([] : List Tri)=ts at h
  induction h with
  | done => rfl
  | rotate _ ih => specialize ih hs; simp at ih ⊢; omega
  | pop => contradiction

theorem toMesh :
    ∃ m : Mesh n, m.A=twice w/2 ∧ m.P=perimeter w ∧
      (∀ p, m.Sharp p ↔ d.optimal p) := by
  have he := d.history.lifted d.sorted.lifted
  rw [List.append_nil] at he
  obtain ⟨r,l,hf,hc⟩ := he
  have hp := rehead d.joined.toPaved (edge_all _) hf
  have hl := hf.length_eq
  obtain ⟨_,heul,k,hk⟩ := d.rings.data
  have hm : faces (d.kept.map Tri.tile)=d.kept.map Tri.face := by
    simp [faces,Function.comp_def,Tri.tile]
  have hg := d.circles.paired
  rw [hl,← hm] at hk
  rw [← hm] at hg
  specialize heul rfl
  rw [List.length_map,hl] at heul
  let m : Mesh n := ⟨d.kept.map Tri.tile,d.cut.reverse.map Tri.face,r,l,k,
    hp,hc,hg,hk,by rw [List.length_map]; exact heul⟩
  have aeq : m.A=twice w/2 := by
    have ha := (d.history.account d.joined.area.1).2.1
    rw [d.joined.area.2] at ha
    change areaSum (faces (d.kept.map Tri.tile)) +
      areaSum (d.cut.reverse.map Tri.face) = _
    rw [hm,List.map_reverse]
    simp only [areas,areaSum,List.map_reverse,List.sum_reverse] at ha ⊢
    linarith
  have peq : m.P=perimeter w := by
    change border (r::l) - stretchSum (d.cut.reverse.map Tri.face)=_
    rw [lengths_agree hf,(d.history.account d.joined.area.1).2.2]
    simp [stretchSum]
  have hh : (∀ f ∈ faces (d.kept.map Tri.tile), f.Equi) ↔
      ∀ t ∈ d.kept, unitTriangle t := by
    rw [hm]
    constructor
    · exact fun h t ht => t.sharp.mp (h t.face (List.mem_map_of_mem ht))
    intro h f hf'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf'
    exact t.sharp.mpr (h t ht)
  have hc0 : m.removed=[] ↔ d.cut=[] := by simp [m]
  have hb : d.cut=[] → m.b=w.length := by
    intro h
    have hs := d.history
    rw [h] at hs
    exact hl.symm.trans (same_length hs).symm
  refine ⟨m,aeq,peq,fun p => ?_⟩
  rw [Mesh.Sharp,peq,hc0,optimal]
  constructor
  · rintro ⟨hx,hy,hp,ht⟩
    exact ⟨hy,(hb hy).symm.trans hx,hp,hh.mp ht⟩
  rintro ⟨hy,hx,hp,ht⟩
  exact ⟨(hb hy).trans hx,hy,hp,hh.mpr ht⟩

theorem bound (hn : 2 ≤ n) (d : Drawing n w) :
    candidate n (bestSteps n) ≤ cost w ∧
    (cost w=candidate n (bestSteps n) ↔ d.optimal (bestSteps n)) := by
  obtain ⟨m,ha,hp,hs⟩ := d.toMesh
  have h := certificate_theorem hn m
  rw [ha,hp,hs] at h
  exact h

end Drawing

/-- Without a term for a center-hull area or perimeter as input, the
conclusion evaluates the cyclic polygon by its actual coordinates. -/
theorem coordinates {n : ℕ} (hn : 2 ≤ n) (z : ℂ) (zs : List ℂ)
    (d : Drawing n (steps z zs)) :
    candidate n (bestSteps n)+π ≤ shoelace z zs/2 + perimeter (steps z zs)+π ∧
    (shoelace z zs/2 + perimeter (steps z zs)+π = candidate n (bestSteps n)+π ↔
      d.optimal (bestSteps n)) := by
  rw [shoelace_closed d.closed,add_le_add_iff_right,add_left_inj]
  exact d.bound hn

theorem coordinates_121 (z : ℂ) (zs : List ℂ) (d : Drawing 121 (steps z zs)) :
    74+203*√3+π ≤ shoelace z zs/2 + perimeter (steps z zs)+π ∧
    (shoelace z zs/2 + perimeter (steps z zs)+π = 74+203*√3+π ↔ d.optimal 37) := by
  obtain ⟨m,ha,hp,hs⟩ := d.toMesh
  have h := exceptional_121 m
  rw [ha,hp,hs] at h
  rw [shoelace_closed d.closed]
  exact h

end GroemerDisks.Plane
end

-- GroemerDisks.Lattice
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Attainment by an explicit lattice polygon. Cut l and h steps off
opposite corners of an axial p by q rectangle. Zero sides are allowed. -/

structure Frame where
  p : ℕ
  q : ℕ
  l : ℕ
  h : ℕ
  lp : l ≤ p
  lq : l ≤ q
  hp : h ≤ p
  hq : h ≤ q

open Finset

def wedge (l : ℕ) : Finset (ℕ × ℕ) :=
  ((range l) ×ˢ (range l)).filter (fun a => a.1+a.2 < l)

theorem mem_wedge {x : ℕ × ℕ} {l : ℕ} :
    x ∈ wedge l ↔ x.1+x.2 < l := by
  simp [wedge]
  omega

theorem wedge_card (l : ℕ) : 2*(wedge l).card=l*(l+1) := by
  induction l with
  | zero => simp [wedge]
  | succ l ih =>
    let line := (range (l+1)).image (fun i => (i,l-i))
    have hm (a : ℕ × ℕ) : a ∈ line ↔ a.1+a.2=l := by
      rcases a with ⟨x,y⟩
      simp [line]
      omega
    have h : wedge (l+1) = wedge l ∪ line := by
      ext a
      rw [mem_wedge,mem_union,mem_wedge,hm]
      omega
    have hd : Disjoint (wedge l) line := by
      apply disjoint_left.mpr
      intro a ha he
      rw [mem_wedge] at ha
      rw [hm] at he
      omega
    have hc : line.card=l+1 := by
      unfold line
      rw [card_image_of_injective _ (by intro i j hi; exact (Prod.mk.inj hi).1),card_range]
    rw [h,card_union_of_disjoint hd,hc]
    linarith

namespace Frame
variable (f : Frame)

def box := range (f.p+1) ×ˢ range (f.q+1)
def reflect (u : ℕ × ℕ) := (f.p-u.1,f.q-u.2)
def top := (wedge f.h).image f.reflect
def lattice := f.box \ (wedge f.l ∪ f.top)
def stepsCount := 2*(f.p+f.q) - (f.l+f.h)

theorem top_test (a : ℕ × ℕ) :
    a ∈ f.top ↔ a.1 ≤ f.p ∧ a.2 ≤ f.q ∧ f.p+f.q < a.1+a.2+f.h := by
  have hp := f.hp
  have hq := f.hq
  rw [top,mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,ha,rfl⟩
    rw [mem_wedge] at ha
    simp only [reflect] at *
    omega
  intro h
  refine ⟨f.reflect a,mem_wedge.mpr ?_,?_⟩
  · simp only [reflect]; omega
  rw [Prod.ext_iff]
  simp only [reflect]
  omega

theorem membership (a : ℕ × ℕ) :
    a ∈ f.lattice ↔ a.1 ≤ f.p ∧ a.2 ≤ f.q ∧ f.l ≤ a.1+a.2 ∧
      a.1+a.2+f.h ≤ f.p+f.q := by
  rw [lattice,mem_sdiff,mem_union,mem_wedge,top_test,box,mem_product,mem_range,mem_range]
  omega

theorem count :
    2*f.lattice.card + f.l*(f.l+1)+f.h*(f.h+1)=2*(f.p+1)*(f.q+1) := by
  have hp := f.hp
  have hq := f.hq
  have hl := f.lp
  have hk := f.lq
  have he : wedge f.l ∪ f.top ⊆ f.box := by
    intro a ha
    rw [mem_union,mem_wedge,top_test] at ha
    rw [box,mem_product,mem_range,mem_range]
    omega
  have hd : Disjoint (wedge f.l) f.top := by
    apply disjoint_left.mpr
    intro a ha ht
    rw [mem_wedge] at ha
    rw [top_test] at ht
    omega
  have hc : f.top.card=(wedge f.h).card := by
    apply card_image_iff.mpr
    intro a ha b hb h
    have h1 := mem_wedge.mp ha
    have h2 := mem_wedge.mp hb
    rw [reflect,reflect,Prod.mk.injEq] at h
    rw [Prod.ext_iff]
    omega
  have hh := card_sdiff_add_card_eq_card he
  rw [card_union_of_disjoint hd,hc,show f.box.card=(f.p+1)*(f.q+1) by simp [box]] at hh
  unfold lattice
  linarith [wedge_card f.l,wedge_card f.h]

theorem edge_count : (f.stepsCount:ℝ)=2*((f.p:ℝ)+f.q)-(f.l+f.h:ℝ) := by
  unfold stepsCount
  rw [Nat.cast_sub (by have := f.lp; have := f.hq; omega)]
  push_cast
  ring

end Frame

def pt (x y : ℝ) : ℂ := ⟨2*x+y, √3*y⟩
def site (a : ℕ × ℕ) := pt a.1 a.2
def Frame.centers (f : Frame) := f.lattice.image site

theorem metric (x y u v : ℝ) :
    dist (pt x y) (pt u v)^2=4*((x-u)^2+(x-u)*(y-v)+(y-v)^2) := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp only [pt,Complex.sub_re,Complex.sub_im]
  linear_combination (y-v)^2 * rt3_sq

theorem integral_norm {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : 1 ≤ a^2 + a*b + b^2 := by
  have hh : 0 < a^2 ∨ 0 < b^2 := h.imp (sq_pos_of_ne_zero ·) (sq_pos_of_ne_zero ·)
  have hs : 0 < a^2 + a*b + b^2 := by
    rcases hh with h1|h1 <;> nlinarith [sq_nonneg (a+b)]
  omega

theorem spaced {a b : ℕ × ℕ} (h : a ≠ b) : 2 ≤ dist (site a) (site b) := by
  have ha : (a.1:ℤ)-b.1 ≠ 0 ∨ (a.2:ℤ)-b.2 ≠ 0 := by
    rw [Ne,Prod.ext_iff] at h
    omega
  have ht := integral_norm ha
  have hs : (1:ℝ) ≤ ((a.1:ℝ)-b.1)^2 + ((a.1:ℝ)-b.1)*((a.2:ℝ)-b.2) +
      ((a.2:ℝ)-b.2)^2 := by
    have hh := (Int.cast_le (R:=ℝ)).mpr ht
    push_cast at hh
    exact hh
  have hl := metric a.1 a.2 b.1 b.2
  unfold site
  nlinarith [dist_nonneg (x:=pt a.1 a.2) (y:=pt b.1 b.2)]

theorem site_inj : Function.Injective site := by
  intro a b h
  by_contra hh
  have ht := spaced hh
  rw [h,dist_self] at ht
  norm_num at ht

theorem Frame.centers_card (f : Frame) : f.centers.card=f.lattice.card :=
  card_image_of_injective _ site_inj

def separated (s : Finset ℂ) := ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 ≤ dist a b

theorem Frame.separation (f : Frame) : separated f.centers := by
  intro a ha b hb h
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact spaced (fun he => h (congrArg site he))

end GroemerDisks.Plane
end

-- GroemerDisks.Heights
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

open Filter Topology
/-! Choose a generic height on a finite point set. We perturb only the
auxiliary heights. In the original plane, all points keep their positions.
A nonzero in-circle sign stays unchanged in the direction needed below. -/

def orient (p q r : ℂ) := det (q-p) (r-p)
def parab (p : ℂ) := dot p p
abbrev Height := ℂ → ℝ

/-- Signed lifting determinant with point s tested against the plane pqr. -/
def gap (h : Height) (p q r s : ℂ) :=
  orient p q r * (h s - h p) - orient p s r * (h q - h p) -
    orient p q s * (h r - h p)

def slack (h : Height) (p c x : ℂ) := h x - h p - 2*dot c (x-p)

theorem slack_sq (p c x : ℂ) :
    slack parab p c x = dist c x ^ 2 - dist c p ^ 2 := by
  rw [dist_eq_norm,dist_eq_norm,← dot_norm,← dot_norm]
  simp only [parab, slack, dot, Complex.sub_re, Complex.sub_im]
  ring

theorem rotate (p q r : ℂ) : orient q r p = orient p q r := by
  simp only [orient,det,Complex.sub_re,Complex.sub_im]
  ring

theorem reverse (p q r : ℂ) : orient q p r = -orient p q r := by
  simp only [orient,det,Complex.sub_re,Complex.sub_im]
  ring

theorem gap_slack (h : Height) (p q r s c : ℂ) :
    gap h p q r s = orient p q r * slack h p c s -
      orient p s r * slack h p c q - orient p q s * slack h p c r := by
  simp only [gap,slack,orient,det,dot,Complex.sub_re,Complex.sub_im]
  ring

theorem slack_move (h : Height) (p q c x : ℂ) :
    slack h q c x = slack h p c x - slack h p c q := by
  simp only [slack,dot,Complex.sub_re,Complex.sub_im]
  ring

@[simp] theorem slack_self (h : Height) (p c : ℂ) : slack h p c p = 0 := by
  simp [slack,dot]

structure Regular (S : Finset ℂ) (h : Height) : Prop where
  strict : ∀ p ∈ S, ∀ x ∈ S, x ≠ p → 0 < slack h p p x
  generic : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ x ∈ S,
    0 < orient p q r → x ≠ p → x ≠ q → x ≠ r → gap h p q r x ≠ 0
  preserve : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ x ∈ S,
    0 ≤ gap h p q r x → 0 ≤ gap parab p q r x

private def Good (S : Finset ℂ) (h : Height) : Prop :=
  (∀ p ∈ S, ∀ x ∈ S, x ≠ p → 0 < slack h p p x) ∧
  (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ x ∈ S,
      gap parab p q r x < 0 → gap h p q r x < 0)

private def change (h : Height) (s : ℂ) (t : ℝ) : Height :=
  fun x => h x + t * (if x = s then 1 else 0)

private theorem cont (h : Height) (s x : ℂ) :
    ContinuousAt (fun t => change h s t x) 0 :=
  continuousAt_const.add (continuousAt_id.mul continuousAt_const)

private theorem contGap (h : Height) (s p q r x : ℂ) :
    ContinuousAt (fun t => gap (change h s t) p q r x) 0 :=
  ((continuousAt_const.mul ((cont h s x).sub (cont h s p))).sub
    (continuousAt_const.mul ((cont h s q).sub (cont h s p)))).sub
      (continuousAt_const.mul ((cont h s r).sub (cont h s p)))

@[simp] private theorem change_zero (h : Height) (s : ℂ) : change h s 0=h := by
  funext x; simp [change]

private theorem openGood {S : Finset ℂ} {h : Height} (hh : Good S h) (s : ℂ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Good S (change h s t) := by
  unfold Good
  apply Filter.Eventually.and
  · apply S.eventually_all.mpr
    intro p hp
    apply S.eventually_all.mpr
    intro x hx
    by_cases e : x = p
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    have hc : ContinuousAt (fun t => slack (change h s t) p p x) 0 :=
      ((cont h s x).sub (cont h s p)).sub continuousAt_const
    exact (continuousAt_const.eventually_lt hc (show (0:ℝ) < slack (change h s 0) p p x
      by rw [change_zero];exact hh.1 p hp x hx e)).mono fun _ ht _ => ht
  apply S.eventually_all.mpr
  intro p hp
  apply S.eventually_all.mpr
  intro q hq
  apply S.eventually_all.mpr
  intro r hr
  apply S.eventually_all.mpr
  intro x hx
  by_cases e : gap parab p q r x < 0
  · exact ((contGap h s p q r x).eventually_lt continuousAt_const
      (show gap (change h s 0) p q r x < (0:ℝ)
        by rw [change_zero];exact hh.2 p hp q hq r hr x hx e)).mono fun _ ht _ => ht
  exact Eventually.of_forall fun _ hn => (e hn).elim

abbrev Quad := ℂ × ℂ × ℂ × ℂ
private def valid (a : Quad) :=
  0 < orient a.1 a.2.1 a.2.2.1 ∧ a.2.2.2 ≠ a.1 ∧ a.2.2.2 ≠ a.2.1 ∧ a.2.2.2 ≠ a.2.2.1
private def evalGap (h : Height) (a : Quad) := gap h a.1 a.2.1 a.2.2.1 a.2.2.2

private theorem avoid (S : Finset ℂ) (A : Finset Quad) :
    ∃ h, Good S h ∧ ∀ a ∈ A, valid a → evalGap h a ≠ 0 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨parab,⟨?_,fun _ _ _ _ _ _ _ _ e => e⟩,by simp⟩
    intro p _ x _ h
    rw [slack_sq,dist_self,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact pow_pos (dist_pos.mpr (Ne.symm h)) _
  | @insert a A _ ih =>
    obtain ⟨h,hg,ha⟩ := ih
    by_cases hv : valid a ∧ evalGap h a = 0
    · rcases a with ⟨p,q,r,s⟩
      have ho : ∀ᶠ t in 𝓝 (0:ℝ), ∀ b ∈ A, valid b → evalGap (change h s t) b ≠ 0 := by
        apply A.eventually_all.mpr
        intro b hb
        by_cases he : valid b
        · have hh : ContinuousAt (fun t => evalGap (change h s t) b) 0 := contGap _ _ _ _ _ _
          have hn : evalGap (change h s 0) b ≠ 0 := by rw [change_zero];exact ha b hb he
          exact (hh.eventually_ne hn).mono fun _ ht _ => ht
        exact Eventually.of_forall fun _ hn => (he hn).elim
      obtain ⟨t,⟨ht,hu⟩,hp⟩ := (((openGood hg s).and ho).filter_mono
        (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and self_mem_nhdsWithin |>.exists
      refine ⟨_,ht,?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · intro hval
        obtain ⟨hd,e1,e2,e3⟩ := hval
        have hid : gap (change h s t) p q r s = gap h p q r s + t*orient p q r := by
          simp only [gap,change,ite_true,ite_eq_right (Ne.symm e1),ite_eq_right (Ne.symm e2),
            ite_eq_right (Ne.symm e3)]
          ring
        change gap (change h s t) p q r s ≠ 0
        rw [hid,show gap h p q r s=0 from hv.2,zero_add]
        exact (mul_pos (show 0 < t from hp) hd).ne'
      exact hu b hb
    exact ⟨h,hg,fun b hb he => (mem_insert.mp hb).elim
      (fun hba => by subst b;exact fun h0 => hv ⟨he,h0⟩) (fun hb' => ha b hb' he)⟩

theorem regular_exists (S : Finset ℂ) : ∃ h, Regular S h := by
  obtain ⟨h,hg,ha⟩ := avoid S (S ×ˢ S ×ˢ S ×ˢ S)
  refine ⟨h,hg.1,?_,?_⟩
  · intro p hp q hq r hr x hx e a b c
    exact ha (p,q,r,x) (by simp [hp,hq,hr,hx]) ⟨e,a,b,c⟩
  intro p hp q hq r hr x hx h0
  exact le_of_not_gt fun h1 => (hg.2 p hp q hq r hr x hx h1).not_ge h0

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Support
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r x c : ℂ}

def Support (S : Finset ℂ) (h : Height) (p c : ℂ) :=
  ∀ x ∈ S, 0 ≤ slack h p c x

structure Link (S : Finset ℂ) (h : Height) (p q : ℂ) : Prop where
  left : p ∈ S
  right : q ∈ S
  ne : p ≠ q
  witness : ∃ c, Support S h p c ∧ slack h p c q = 0

structure Cell (S : Finset ℂ) (h : Height) (p q r : ℂ) : Prop where
  first : p ∈ S
  second : q ∈ S
  third : r ∈ S
  pos : 0 < orient p q r
  witness : ∃ c, Support S h p c ∧ slack h p c q = 0 ∧ slack h p c r = 0

theorem Support.rebase (a : Support S h p c) (b : slack h p c q = 0) :
    Support S h q c := by
  intro x hx
  rw [slack_move h p q,b,sub_zero]
  exact a x hx

theorem Link.symm (e : Link S h p q) : Link S h q p := by
  obtain ⟨c,a,b⟩ := e.witness
  exact ⟨e.right,e.left,e.ne.symm,c,a.rebase b,by rw [slack_move h p q,slack_self,b,sub_zero]⟩

theorem Cell.cycle (f : Cell S h p q r) : Cell S h q r p := by
  obtain ⟨c,a,b,d⟩ := f.witness
  refine ⟨f.second,f.third,f.first,by rw [rotate]; exact f.pos,c,a.rebase b,?_,?_⟩
  · rw [slack_move h p q,b,d,sub_zero]
  rw [slack_move h p q,b,slack_self,sub_zero]

theorem Cell.edge (f : Cell S h p q r) : Link S h p q := by
  obtain ⟨c,a,b,_⟩ := f.witness
  refine ⟨f.first,f.second,?_,c,a,b⟩
  have h0 := f.pos
  rintro rfl
  simp [orient,det] at h0

theorem Cell.gap_nonneg (f : Cell S h p q r) (hx : x ∈ S) :
    0 ≤ gap h p q r x := by
  obtain ⟨c,a,b,d⟩ := f.witness
  rw [gap_slack _ _ _ _ _ c,b,d,mul_zero,mul_zero,sub_zero,sub_zero]
  exact mul_nonneg f.pos.le (a x hx)

theorem gap_swap (h : Height) (p q r x : ℂ) :
    gap h p q r x = -gap h p q x r := by
  have hd : orient p x r = -orient p r x := by
    simp only [orient,det];ring
  rw [gap,gap,hd]
  ring

/-- Each directed edge sees at most one triangle on the left. -/
theorem Cell.unique (g : Regular S h) (f : Cell S h p q r) (a : Cell S h p q x) : r=x := by
  by_contra e
  have hh := g.generic _ f.first _ f.second _ f.third _ a.third f.pos
    a.cycle.cycle.edge.ne a.cycle.edge.ne.symm (Ne.symm e)
  have h1 := a.gap_nonneg f.third
  rw [gap_swap] at h1
  exact hh (le_antisymm (by linarith) (f.gap_nonneg a.third))

def shift (c d : ℂ) (t : ℝ) : ℂ := ⟨c.re+t*d.re/2, c.im+t*d.im/2⟩
def normal (p q : ℂ) : ℂ := ⟨-(q-p).im,(q-p).re⟩
theorem normal_dot (p q x : ℂ) : dot (normal p q) (x-p) = orient p q x := by
  simp only [dot,normal,orient,det]
  ring

theorem tilt (h : Height) (p c d x : ℂ) (t : ℝ) :
    slack h p (shift c d t) x = slack h p c x - t*dot d (x-p) := by
  simp only [slack,shift,dot]
  ring

/-- Tilt a supporting plane about its anchor until it makes first contact
with a site in the selected open half-plane. -/
theorem Support.pivot (a : Support S h p c) (d : ℂ)
    (hd : ∃ x ∈ S, 0 < dot d (x-p)) :
    ∃ t : ℝ, 0 ≤ t ∧ Support S h p (shift c d t) ∧
      ∃ x ∈ S, 0 < dot d (x-p) ∧ slack h p (shift c d t) x=0 := by
  classical
  let A := S.filter fun x => 0 < dot d (x-p)
  have hn : A.Nonempty := by
    obtain ⟨x,hx,ht⟩ := hd
    exact ⟨x,mem_filter.mpr ⟨hx,ht⟩⟩
  obtain ⟨r,hr,hm⟩ := A.exists_min_image (fun x => slack h p c x / dot d (x-p)) hn
  obtain ⟨hrs,hrd⟩ := mem_filter.mp hr
  have ht := div_nonneg (a _ hrs) hrd.le
  refine ⟨_,ht,?_,r,hrs,hrd,?_⟩
  · intro y hy
    rw [tilt,sub_nonneg]
    rcases le_or_gt (dot d (y-p)) 0 with h0|h0
    · exact (mul_nonpos_of_nonneg_of_nonpos ht h0).trans (a _ hy)
    exact (le_div_iff₀ h0).mp (hm _ (mem_filter.mpr ⟨hy,h0⟩))
  rw [tilt,div_mul_cancel₀ _ hrd.ne',sub_self]

theorem Regular.start (g : Regular S h) (hp : p ∈ S) : Support S h p p := by
  intro x hx
  rcases eq_or_ne x p with rfl|hn
  · exact (slack_self ..).ge
  exact (g.strict _ hp _ hx hn).le

theorem Regular.ascend (g : Regular S h) (hp : p ∈ S) (d : ℂ)
    (hd : ∃ x ∈ S, 0 < dot d (x-p)) :
    ∃ q, Link S h p q ∧ 0 < dot d (q-p) := by
  obtain ⟨t,_,hc,q,hq,h1,h2⟩ := (g.start hp).pivot d hd
  refine ⟨q,⟨hp,hq,?_,_,hc,h2⟩,h1⟩
  rintro rfl
  simp [dot] at h1

theorem Link.fill (e : Link S h p q) (hd : ∃ r ∈ S, 0 < orient p q r) :
    ∃ r, Cell S h p q r := by
  obtain ⟨c,a,b⟩ := e.witness
  obtain ⟨t,_,hc,r,hr,h1,h2⟩ := a.pivot (normal p q) (by simpa only [normal_dot])
  rw [normal_dot] at h1
  refine ⟨r,e.left,e.right,hr,h1,_,hc,?_,h2⟩
  rw [tilt,b,normal_dot]
  simp only [orient,det]
  ring

/-- With two points on an edge, every further site is forced to the
opposite weak half-plane if there is no left incident face. -/
theorem Link.boundary (e : Link S h p q) :
    (¬∃ r, Cell S h p q r) ↔ ∀ x ∈ S, orient p q x ≤ 0 := by
  constructor
  · exact fun hn x hx => le_of_not_gt fun hh => hn (e.fill ⟨x,hx,hh⟩)
  rintro hb ⟨r,f⟩
  exact f.pos.not_ge (hb _ f.third)

theorem through (p q r : ℂ) (h : Height) (hp : 0 < orient p q r) :
    ∃ c : ℂ, slack h p c q=0 ∧ slack h p c r=0 := by
  refine ⟨⟨((h q-h p)*(r-p).im-(h r-h p)*(q-p).im)/(2*orient p q r),
    ((h r-h p)*(q-p).re-(h q-h p)*(r-p).re)/(2*orient p q r)⟩,?_,?_⟩ <;>
    simp only [slack,dot] <;> field_simp <;> unfold orient det <;> ring

/-- The selected triangle has an empty circumdisk in the original metric. -/
theorem Cell.empty (g : Regular S h) (f : Cell S h p q r) :
    ∃ c : ℂ, dist c q=dist c p ∧ dist c r=dist c p ∧ ∀ x ∈ S, dist c p ≤ dist c x := by
  obtain ⟨c,a,b⟩ := through p q r parab f.pos
  refine ⟨c,?_,?_,?_⟩
  · rw [slack_sq] at a
    nlinarith [dist_nonneg (x:=c) (y:=p),dist_nonneg (x:=c) (y:=q)]
  · rw [slack_sq] at b
    nlinarith [dist_nonneg (x:=c) (y:=p),dist_nonneg (x:=c) (y:=r)]
  intro x hx
  have hh := g.preserve _ f.first _ f.second _ f.third _ hx (f.gap_nonneg hx)
  rw [gap_slack _ _ _ _ _ c,a,b,mul_zero,mul_zero,sub_zero,sub_zero] at hh
  have he := nonneg_of_mul_nonneg_right hh f.pos
  rw [slack_sq] at he
  nlinarith [dist_nonneg (x:=c) (y:=x),dist_nonneg (x:=c) (y:=p)]

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Panels
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

abbrev Arc := ℂ × ℂ
def vec (e : Arc) := e.2 - e.1
def cross (e : Arc) := det e.1 e.2

structure Flag (S : Finset ℂ) (h : Height) where
  p : ℂ
  q : ℂ
  r : ℂ
  cell : Cell S h p q r

def Flag.dir (a : Flag S h) : Arc := (a.p,a.q)

def Flag.facet (a : Flag S h) : Facet :=
  ⟨a.q-a.p,a.r-a.q,a.p-a.r,by abel,by
    convert a.cell.pos using 1
    simp only [orient,det,Complex.sub_re,Complex.sub_im]
    ring⟩

theorem Flag.across (g : Regular S h) (a b : Flag S h) (he : a.dir.swap = b.dir) :
    a.facet.neighbors b.facet := by
  obtain ⟨c,hq,hr,hb⟩ := a.cell.empty g
  have hp : a.q=b.p := congrArg Prod.fst he
  have hk : a.p=b.q := congrArg Prod.snd he
  unfold Facet.neighbors facet
  dsimp only
  rw [← hp,← hk,neg_sub,neg_sub]
  refine ⟨rfl,c-a.p,?_,?_,?_⟩ <;> rw [dist_sub_right,← dist_eq_norm]
  · exact hq
  · exact hr
  exact hb _ b.cell.third

structure Panel (S : Finset ℂ) (h : Height) extends Flag S h where
  t : Tri
  ueq : t.u = q-p
  veq : t.v = r-q
  weq : t.w = p-r

def Panel.flags (a : Panel S h) : List (Flag S h) :=
  [a.toFlag,⟨a.q,a.r,a.p,a.cell.cycle⟩,⟨a.r,a.p,a.q,a.cell.cycle.cycle⟩]

def Panel.arcs (a : Panel S h) : List Arc := [(a.p,a.q),(a.q,a.r),(a.r,a.p)]

theorem Panel.facets (a : Panel S h) : a.flags.map Flag.facet = a.t.facets := by
  cases a with
  | mk f t hu hv hw =>
    cases t
    dsimp only at hu hv hw
    subst_vars
    rfl

theorem Panel.distinct (a : Panel S h) : a.arcs.Nodup := by
  simp [arcs,a.cell.edge.ne,a.cell.cycle.edge.ne,a.cell.cycle.cycle.edge.ne.symm]

def arcs (ts : List (Panel S h)) := ts.flatMap Panel.arcs

@[simp] theorem arcs_cons (a : Panel S h) (ts : List (Panel S h)) :
    arcs (a::ts) = a.arcs ++ arcs ts := rfl

theorem arc_info {ts : List (Panel S h)} (he : (p,q) ∈ arcs ts) :
    ∃ r, Cell S h p q r ∧ (q,r) ∈ arcs ts ∧ (r,p) ∈ arcs ts := by
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp he
  have sub : ∀ e ∈ a.arcs, e ∈ arcs ts := fun e h => List.mem_flatMap.mpr ⟨a,ha,h⟩
  simp only [Panel.arcs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hb
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,a.cell,sub _ (by simp [Panel.arcs]),sub _ (by simp [Panel.arcs])⟩
  · exact ⟨_,a.cell.cycle,sub _ (by simp [Panel.arcs]),sub _ (by simp [Panel.arcs])⟩
  · exact ⟨_,a.cell.cycle.cycle,sub _ (by simp [Panel.arcs]),sub _ (by simp [Panel.arcs])⟩

theorem arc_next (g : Regular S h) {ts : List (Panel S h)} (f : Cell S h p q r)
    (he : (p,q) ∈ arcs ts) : (q,r) ∈ arcs ts ∧ (r,p) ∈ arcs ts := by
  obtain ⟨s,a,b,c⟩ := arc_info he
  rw [f.unique g a]
  exact ⟨b,c⟩

theorem Cell.panel (hs : separated S) (f : Cell S h p q r) :
    ∃ a : Panel S h, (p,q) ∈ a.arcs ∧ (q,r) ∈ a.arcs ∧ (r,p) ∈ a.arcs ∧
      ∀ e ∈ a.arcs, e=(p,q) ∨ e=(q,r) ∨ e=(r,p) := by
  obtain ⟨t,ht⟩ := from_points _ _ _ f.pos
    (hs _ f.second _ f.first f.edge.ne.symm)
    (hs _ f.third _ f.second f.cycle.edge.ne.symm)
    (hs _ f.first _ f.third f.cycle.cycle.edge.ne.symm)
  simp only [List.cons.injEq,and_true] at ht
  rcases ht with ⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩
  · refine ⟨⟨⟨_,_,_,f⟩,t,u,v,w⟩,?_⟩
    simp [Panel.arcs]
  · refine ⟨⟨⟨_,_,_,f.cycle⟩,t,u,v,w⟩,?_⟩
    simp [Panel.arcs]
  · refine ⟨⟨⟨_,_,_,f.cycle.cycle⟩,t,u,v,w⟩,?_⟩
    simp [Panel.arcs]

structure Complete (ts : List (Panel S h)) : Prop where
  unique : (arcs ts).Nodup
  cover : ∀ {p q r}, Cell S h p q r → (p,q) ∈ arcs ts

/-- A finite list with one panel per lower triangle. Each side appears
at most once with a specified orientation, even in cocircular examples. -/
theorem panels_exist (g : Regular S h) (hs : separated S) :
    ∃ ts : List (Panel S h), Complete ts := by
  classical
  suffices aux : ∀ A : Finset Arc, ∃ ts : List (Panel S h), (arcs ts).Nodup ∧
      ∀ p q, (p,q) ∈ A → ∀ r, Cell S h p q r → (p,q) ∈ arcs ts by
    obtain ⟨ts,hn,hc⟩ := aux (S ×ˢ S)
    exact ⟨ts,hn,fun f => hc _ _ (mem_product.mpr ⟨f.first,f.second⟩) _ f⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨[],by simp [arcs]⟩
  | @insert e A _ ih =>
    obtain ⟨p,q⟩ := e
    obtain ⟨ts,hn,hc⟩ := ih
    by_cases step : ∃ r, Cell S h p q r ∧ (p,q) ∉ arcs ts
    · obtain ⟨r,f,hno⟩ := step
      obtain ⟨a,b,_,_,only⟩ := f.panel hs
      refine ⟨a::ts,?_,?_⟩
      · rw [arcs_cons,List.nodup_append]
        refine ⟨a.distinct,hn,?_⟩
        rintro e he _ hmem rfl
        rcases only e he with rfl|rfl|rfl
        · exact hno hmem
        · exact hno (arc_next g f.cycle hmem).2
        exact hno (arc_next g f.cycle.cycle hmem).1
      intro x y he z hx
      rw [arcs_cons,List.mem_append]
      rcases mem_insert.mp he with he|he
      · left; rw [he]; exact b
      exact .inr (hc _ _ he z hx)
    refine ⟨ts,hn,?_⟩
    intro x y he z hx
    rcases mem_insert.mp he with he|he
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact by_contra fun h => step ⟨z,hx,h⟩
    exact hc _ _ he z hx

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Rim
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

/-- A directed supporting segment with no site in its relative interior.
On a line this condition counts every elementary interval in both directions. -/
structure HullSide (S : Finset ℂ) (p q : ℂ) : Prop where
  left : p ∈ S
  right : q ∈ S
  ne : p ≠ q
  side : ∀ x ∈ S, 0 ≤ orient p q x
  short : ∀ x ∈ S, orient p q x=0 →
    dot (q-p) (x-p) ≤ 0 ∨ dot (q-p) (q-p) ≤ dot (q-p) (x-p)

def rim (S : Finset ℂ) : List Arc := by
  classical
  exact ((S ×ˢ S).filter fun e => HullSide S e.1 e.2).toList

@[simp] theorem mem_rim : (p,q) ∈ rim S ↔ HullSide S p q := by
  classical
  simp only [rim,mem_toList,mem_filter,mem_product]
  exact ⟨And.right,fun a => ⟨⟨a.left,a.right⟩,a⟩⟩

theorem rim_simple (S : Finset ℂ) : (rim S).Nodup := nodup_toList _

theorem len_pos (hn : p ≠ q) : 0 < dot (q-p) (q-p) := by
  rw [dot_norm]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))

theorem line_slack (h : Height) (p q x c z : ℂ) (ho : orient p q x=0) :
    dot (q-p) (q-p) * slack h p c x =
      dot (q-p) (q-p) * slack h p z x +
        dot (q-p) (x-p)*(slack h p c q - slack h p z q) := by
  simp only [orient,slack,dot,det] at ho ⊢
  linear_combination (-2*((q-p).re*(c.im-z.im)-(q-p).im*(c.re-z.re)))*ho

theorem Link.short (g : Regular S h) (a : Link S h p q)
    (x : ℂ) (hx : x ∈ S) (ho : orient p q x=0) :
    dot (q-p) (x-p) ≤ 0 ∨ dot (q-p) (q-p) ≤ dot (q-p) (x-p) := by
  by_contra! hn
  have xp : x ≠ p := by rintro rfl; simp [dot] at hn
  have xq : x ≠ q := by rintro rfl; exact lt_irrefl _ hn.2
  obtain ⟨c,hc,he⟩ := a.witness
  have hh := line_slack h p q x c x ho
  rw [he,slack_move h x p x x,slack_move h x p x q,slack_self] at hh
  linarith [mul_nonneg (len_pos a.ne).le (hc x hx),
    mul_pos hn.1 (g.strict _ hx _ a.right xq.symm),
    mul_pos (sub_pos.mpr hn.2) (g.strict _ hx _ a.left xp.symm)]

theorem HullSide.link (g : Regular S h) (a : HullSide S p q) : Link S h p q := by
  classical
  have hd := len_pos a.ne
  let c := shift p (q-p) (slack h p p q / dot (q-p) (q-p))
  have he : slack h p c q=0 := by
    rw [show c = _ from rfl,tilt,div_mul_cancel₀ _ hd.ne',sub_self]
  have line (x : ℂ) (hx : x ∈ S) (ho : orient p q x=0) : 0 ≤ slack h p c x := by
    apply nonneg_of_mul_nonneg_right _ hd
    rcases a.short x hx ho with hp|hq
    · rw [line_slack h p q x c p ho,he]
      exact add_nonneg (mul_nonneg hd.le (g.start a.left _ hx))
        (mul_nonneg_of_nonpos_of_nonpos hp (sub_nonpos.mpr (g.start a.left _ a.right)))
    rw [line_slack h p q x c q ho,he,slack_move h q p q x,slack_move h q p q q,slack_self]
    linarith [mul_nonneg hd.le (g.start a.right _ hx),
      mul_nonneg (sub_nonneg.mpr hq) (g.start a.right _ a.left)]
  refine ⟨a.left,a.right,a.ne,?_⟩
  let A := S.filter fun x => 0 < orient p q x
  by_cases hn : A.Nonempty
  · obtain ⟨r,_,hm⟩ := A.exists_min_image (fun x => slack h p c x / orient p q x) hn
    refine ⟨shift c (normal p q) (slack h p c r / orient p q r),?_,?_⟩
    · intro x hx
      rw [tilt,normal_dot]
      rcases (a.side _ hx).eq_or_lt with h0|h0
      · rw [← h0,mul_zero,sub_zero]
        exact line _ hx h0.symm
      exact sub_nonneg.mpr ((le_div_iff₀ h0).mp (hm _ (mem_filter.mpr ⟨hx,h0⟩)))
    rw [tilt,normal_dot,he]
    simp [orient,det,mul_comm]
  refine ⟨c,fun x hx => line x hx ?_,he⟩
  exact le_antisymm (le_of_not_gt fun hr => hn ⟨x,mem_filter.mpr ⟨hx,hr⟩⟩) (a.side _ hx)

theorem rim_iff (g : Regular S h) :
    (p,q) ∈ rim S ↔ Link S h p q ∧ ¬∃ r, Cell S h q p r := by
  rw [mem_rim]
  constructor
  · intro a
    refine ⟨a.link g,(a.link g).symm.boundary.mpr fun x hx => ?_⟩
    rw [reverse]; exact neg_nonpos.mpr (a.side _ hx)
  rintro ⟨a,b⟩
  refine ⟨a.left,a.right,a.ne,fun x hx => ?_,a.short g⟩
  have ht := a.symm.boundary.mp b x hx
  rw [reverse] at ht
  exact neg_nonpos.mp ht

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Balance
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

/-- Interior sides from the panels and exterior sides from the hull. -/
def pool (ts : List (Panel S h)) := arcs ts ++ (rim S).map Prod.swap

variable {ts : List (Panel S h)}

theorem Complete.arc (c : Complete ts) : (p,q) ∈ arcs ts ↔ ∃ r, Cell S h p q r := by
  constructor
  · intro e
    obtain ⟨r,f,_⟩ := arc_info e
    exact ⟨r,f⟩
  rintro ⟨r,f⟩
  exact c.cover f

theorem mem_flip (l : List Arc) : (p,q) ∈ l.map Prod.swap ↔ (q,p) ∈ l := by
  constructor
  · intro a
    obtain ⟨e,he,eq⟩ := List.mem_map.mp a
    rw [show (q,p)=e by rw [← Prod.swap_swap e,eq]; rfl]
    exact he
  intro a
  exact List.mem_map.mpr ⟨(q,p),a,rfl⟩

theorem Complete.pool_iff (g : Regular S h) (c : Complete ts) :
    (p,q) ∈ pool ts ↔ Link S h p q := by
  rw [pool,List.mem_append,mem_flip,rim_iff g,c.arc]
  constructor
  · rintro (⟨r,f⟩|⟨e,_⟩)
    · exact f.edge
    exact e.symm
  intro e
  exact or_iff_not_imp_left.mpr (fun f => ⟨e.symm,f⟩)

theorem Complete.simple (g : Regular S h) (c : Complete ts) : (pool ts).Nodup := by
  rw [pool,List.nodup_append]
  refine ⟨c.unique,(rim_simple S).map Prod.swap_injective,?_⟩
  rintro ⟨p,q⟩ ha _ hb rfl
  exact ((rim_iff g).mp ((mem_flip _).mp hb)).2 (c.arc.mp ha)

theorem Complete.flip (g : Regular S h) (c : Complete ts) :
    (pool ts).Perm ((pool ts).map Prod.swap) := by
  apply (List.perm_ext_iff_of_nodup (c.simple g)
    ((c.simple g).map Prod.swap_injective)).mpr
  rintro ⟨p,q⟩
  rw [mem_flip,c.pool_iff g,c.pool_iff g]
  exact ⟨Link.symm,Link.symm⟩

theorem arc_length (l : List (Panel S h)) : (arcs l).length = 3*l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [arcs_cons,List.length_append,ih]
    simp [Panel.arcs]; omega

theorem pool_length (ts : List (Panel S h)) :
    (pool ts).length = 3*ts.length + (rim S).length := by
  rw [pool,List.length_append,arc_length,List.length_map]

def surface (ts : List (Panel S h)) := (ts.map fun a => a.t.face.area).sum
def hullArea (S : Finset ℂ) := ((rim S).map cross).sum / 2
def hullLength (S : Finset ℂ) := perimeter ((rim S).map vec)

theorem internal_area (ts : List (Panel S h)) :
    ((arcs ts).map cross).sum = 2 * surface ts := by
  induction ts with
  | nil => simp [surface,arcs]
  | cons a ts ih =>
    rw [arcs_cons,List.map_append,List.sum_append,ih]
    simp only [Panel.arcs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      surface,Tri.area,a.ueq,a.veq,cross,det,Complex.sub_re,Complex.sub_im]
    ring

theorem flip_cross (l : List Arc) :
    ((l.map Prod.swap).map cross).sum = -(l.map cross).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.sum_cons,ih,cross,Prod.fst_swap,Prod.snd_swap,det]
    ring

/-- The sum of determinants of the supporting segments is independent
of the chosen generic lifting. All inner edges cancel exactly. -/
theorem Complete.area (g : Regular S h) (c : Complete ts) : hullArea S = surface ts := by
  have he := ((c.flip g).map cross).sum_eq
  rw [flip_cross,pool,List.map_append,List.sum_append,internal_area,flip_cross] at he
  unfold hullArea
  linarith

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Sweep
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {x d : ℂ}

def Generic (S : Finset ℂ) (d : ℂ) :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dot d p ≠ dot d q

theorem direction (S : Finset ℂ) : ∃ d, Generic S d := by
  obtain ⟨t,ht⟩ := ((S ×ˢ S).image fun e =>
    (e.2.re - e.1.re)/(e.1.im-e.2.im)).exists_notMem
  refine ⟨⟨1,t⟩,?_⟩
  intro p hp q hq hn he
  simp only [dot,one_mul] at he
  by_cases hi : p.im=q.im
  · rw [hi] at he
    exact hn (Complex.ext (by linarith) hi)
  exact ht (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,
    (div_eq_iff (sub_ne_zero.mpr hi)).mpr (by dsimp; linarith)⟩)

theorem diff_dot (d p q : ℂ) : dot d (q-p) = dot d q - dot d p := by
  simp only [dot,Complex.sub_re,Complex.sub_im]; ring

theorem Cell.no_skip (g : Regular S h) (f : Cell S h p q r) (e : Link S h p x)
    (hx : 0 < orient p q x) (hy : 0 < orient p x r) : False := by
  have xq : x ≠ q := by rintro rfl; simp [orient,det,mul_comm] at hx
  have xr : x ≠ r := by rintro rfl; simp [orient,det,mul_comm] at hy
  have hn := g.generic _ f.first _ f.second _ f.third _ e.right f.pos e.ne.symm xq xr
  obtain ⟨c,hc,hx0⟩ := e.witness
  apply hn
  refine le_antisymm ?_ (f.gap_nonneg e.right)
  rw [gap_slack _ _ _ _ _ c,hx0]
  linarith [mul_nonneg hy.le (hc _ f.second),mul_nonneg hx.le (hc _ f.third)]

/-- Among the links leaving a site towards higher sites, the last one
counterclockwise cannot begin a face having that site as its minimum. -/
structure Last (S : Finset ℂ) (h : Height) (d p q : ℂ) : Prop where
  link : Link S h p q
  up : dot d p < dot d q
  final : ∀ x, Link S h p x → dot d p < dot d x → orient p q x ≤ 0

theorem last_exists (g : Regular S h) (hp : p ∈ S) (hd : ∃ x ∈ S, dot d p < dot d x) :
    ∃ q, Last S h d p q := by
  classical
  let A := S.filter fun y => Link S h p y ∧ dot d p < dot d y
  have hn : A.Nonempty := by
    obtain ⟨x,hx,hup⟩ := hd
    obtain ⟨y,hy,hu⟩ := g.ascend hp d ⟨x,hx,by rw [diff_dot]; exact sub_pos.mpr hup⟩
    rw [diff_dot] at hu
    exact ⟨y,mem_filter.mpr ⟨hy.right,hy,sub_pos.mp hu⟩⟩
  obtain ⟨q,hq,hm⟩ := A.exists_max_image
    (fun x => det d (x-p) / dot d (x-p)) hn
  obtain ⟨_,eq,qu⟩ := mem_filter.mp hq
  refine ⟨q,eq,qu,?_⟩
  intro x ex xu
  have hq0 : 0 < dot d (q-p) := by rw [diff_dot]; exact sub_pos.mpr qu
  have hx0 : 0 < dot d (x-p) := by rw [diff_dot]; exact sub_pos.mpr xu
  have le := (div_le_div_iff₀ hx0 hq0).mp (hm x (mem_filter.mpr ⟨ex.right,ex,xu⟩))
  have dd : 0 < dot d d := by
    rw [dot_norm]
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    rintro rfl
    simp [dot] at hq0
  apply nonpos_of_mul_nonpos_right _ dd
  simp only [dot,det,orient] at le ⊢
  linarith

theorem Last.unique (g : Regular S h) (a : Last S h d p q) (b : Last S h d p x) :
    q=x := by
  have o := a.final x b.link b.up
  have o' := b.final q a.link a.up
  have line : orient p q x = 0 := by
    simp only [orient,det] at *
    linarith
  have line' : orient p x q = 0 := by
    simp only [orient,det] at line ⊢
    linarith
  have hq : 0 < dot d (q-p) := by rw [diff_dot]; exact sub_pos.mpr a.up
  have hx : 0 < dot d (x-p) := by rw [diff_dot]; exact sub_pos.mpr b.up
  have pos : 0 < dot (q-p) (x-p) := by
    apply pos_of_mul_pos_right _ hq.le
    have he := mul_pos (len_pos a.link.ne) hx
    simp only [dot,orient,det] at line he ⊢
    have eq : dot (q-p) (q-p) * dot d (x-p) = dot d (q-p) * dot (q-p) (x-p) := by
      simp only [dot]
      linear_combination ((q-p).re*d.im-(q-p).im*d.re)*line
    unfold dot at eq
    linarith
  have pos' : 0 < dot (x-p) (q-p) := by unfold dot at *; linarith
  have he := (a.link.short g x b.link.right line).resolve_left pos.not_ge
  have he' := (b.link.short g q a.link.right line').resolve_left pos'.not_ge
  by_contra ne
  have hn := len_pos ne
  simp only [dot,Complex.sub_re,Complex.sub_im] at hn he he'
  linarith

def Lead (S : Finset ℂ) (h : Height) (d p q : ℂ) :=
  dot d p < dot d q ∧ ∃ r, Cell S h p q r ∧ dot d p < dot d r

theorem Last.unused (a : Last S h d p q) : ¬Lead S h d p q := by
  rintro ⟨_,r,f,hr⟩
  exact f.pos.not_ge (a.final _ f.cycle.cycle.edge.symm hr)

theorem lead_or_last (g : Regular S h) (e : Link S h p q) (hu : dot d p < dot d q) :
    Lead S h d p q ∨ Last S h d p q := by
  by_cases hh : ∃ x, Link S h p x ∧ dot d p < dot d x ∧ 0 < orient p q x
  · obtain ⟨x,ex,hx,ho⟩ := hh
    obtain ⟨r,f⟩ := e.fill ⟨_,ex.right,ho⟩
    refine .inl ⟨hu,r,f,?_⟩
    by_contra! hr
    apply f.no_skip g ex ho
    have he : orient p x r * dot d (q-p) =
        orient p q r * dot d (x-p) - orient p q x * dot d (r-p) := by
      simp only [orient,det,dot]; ring
    rw [diff_dot,diff_dot,diff_dot] at he
    apply pos_of_mul_pos_left _ (sub_nonneg.mpr hu.le)
    rw [he]
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos ho.le (sub_nonpos.mpr hr)).trans_lt
      (mul_pos f.pos (sub_pos.mpr hx)))
  exact .inr ⟨e,hu,fun x ex hx => le_of_not_gt fun o => hh ⟨x,ex,hx,o⟩⟩

end GroemerDisks.Plane.Net
end

-- GroemerDisks.SweepCount
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {d : ℂ} {ts : List (Panel S h)}

theorem Panel.one (g : Regular S h) (u : Generic S d) (a : Panel S h) :
    ∃ e ∈ a.arcs, Lead S h d e.1 e.2 ∧
      ∀ f ∈ a.arcs, Lead S h d f.1 f.2 → f=e := by
  have hp := u _ a.cell.first _ a.cell.second a.cell.edge.ne
  have hq := u _ a.cell.second _ a.cell.third a.cell.cycle.edge.ne
  have hr := u _ a.cell.third _ a.cell.first a.cell.cycle.cycle.edge.ne
  have test {x y z : ℂ} (f : Cell S h x y z) :
      Lead S h d x y ↔ dot d x < dot d y ∧ dot d x < dot d z := by
    constructor
    · rintro ⟨hxy,w,b,hw⟩
      rw [f.unique g b]
      exact ⟨hxy,hw⟩
    exact fun h => ⟨h.1,z,f,h.2⟩
  have ex : (dot d a.p < dot d a.q ∧ dot d a.p < dot d a.r) ∨
      (dot d a.q < dot d a.r ∧ dot d a.q < dot d a.p) ∨
      (dot d a.r < dot d a.p ∧ dot d a.r < dot d a.q) := by grind
  rcases ex with ex|ex|ex
  · refine ⟨(a.p,a.q),by simp [arcs],(test a.cell).mpr ex,?_⟩
    simp only [arcs,List.forall_mem_cons,test a.cell,test a.cell.cycle,
      test a.cell.cycle.cycle]; grind
  · refine ⟨(a.q,a.r),by simp [arcs],(test a.cell.cycle).mpr ex,?_⟩
    simp only [arcs,List.forall_mem_cons,test a.cell,test a.cell.cycle,
      test a.cell.cycle.cycle]; grind
  · refine ⟨(a.r,a.p),by simp [arcs],(test a.cell.cycle.cycle).mpr ex,?_⟩
    simp only [arcs,List.forall_mem_cons,test a.cell,test a.cell.cycle,
      test a.cell.cycle.cycle]; grind

theorem leaders (g : Regular S h) (u : Generic S d) (n : (arcs ts).Nodup) :
    ∃ l : List Arc, l.Nodup ∧ l.length=ts.length ∧
      ∀ e, e ∈ l ↔ e ∈ arcs ts ∧ Lead S h d e.1 e.2 := by
  induction ts with
  | nil => exact ⟨[],by simp [arcs]⟩
  | cons a ts ih =>
    rw [arcs_cons,List.nodup_append] at n
    obtain ⟨e,he,hu,hw⟩ := a.one g u
    obtain ⟨l,hn,hl,hh⟩ := ih n.2.1
    refine ⟨e::l,List.nodup_cons.mpr ⟨?_,hn⟩,by simp [hl],?_⟩
    · intro ht
      exact n.2.2 e he e ((hh e).mp ht).1 rfl
    intro b
    rw [List.mem_cons,arcs_cons,List.mem_append,hh]
    constructor
    · rintro (rfl|⟨hb,hb'⟩)
      · exact ⟨.inl he,hu⟩
      exact ⟨.inr hb,hb'⟩
    rintro ⟨ha|ha,hb⟩
    · exact .inl (hw _ ha hb)
    exact .inr ⟨ha,hb⟩

theorem spares (g : Regular S h) (u : Generic S d) (hs : S.Nonempty) :
    ∃ l : List Arc, l.Nodup ∧ l.length + 1 = S.card ∧
      ∀ e, e ∈ l ↔ Last S h d e.1 e.2 := by
  classical
  obtain ⟨m,hm,hmax⟩ := S.exists_max_image (dot d) hs
  have aux : ∀ x, ∃ y, x ∈ S.erase m → Last S h d x y := by
    intro x
    by_cases hx : x ∈ S.erase m
    · obtain ⟨hne,hx⟩ := mem_erase.mp hx
      obtain ⟨y,hy⟩ := last_exists g hx ⟨m,hm,lt_of_le_of_ne (hmax x hx) (u _ hx _ hm hne)⟩
      exact ⟨y,fun _ => hy⟩
    exact ⟨m,fun h => False.elim (hx h)⟩
  choose f hf using aux
  refine ⟨(S.erase m).toList.map fun x => (x,f x),
    (nodup_toList _).map (fun x y eq => congrArg Prod.fst eq),?_,?_⟩
  · rw [List.length_map,length_toList,card_erase_add_one hm]
  rintro ⟨p,q⟩
  constructor
  · intro a
    obtain ⟨x,hx,e⟩ := List.mem_map.mp a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact hf _ (mem_toList.mp hx)
  intro a
  have hne : p ≠ m := by
    rintro rfl
    exact a.up.not_ge (hmax _ a.link.right)
  have he := mem_erase.mpr ⟨hne,a.link.left⟩
  exact List.mem_map.mpr ⟨p,mem_toList.mpr he,Prod.ext rfl ((hf p he).unique g a)⟩

theorem Complete.rising (g : Regular S h) (c : Complete ts) (u : Generic S d)
    (hs : S.Nonempty) :
    ∃ l : List Arc, l.Nodup ∧ l.length+1 = ts.length+S.card ∧
      ∀ p q, (p,q) ∈ l ↔ Link S h p q ∧ dot d p < dot d q := by
  obtain ⟨l,hl,nl,ml⟩ := leaders g u c.unique
  obtain ⟨k,hk,nk,mk⟩ := spares g u hs
  refine ⟨l++k,List.nodup_append.mpr ⟨hl,hk,?_⟩,by rw [List.length_append]; omega,?_⟩
  · rintro e he _ he' rfl
    exact ((mk e).mp he').unused ((ml e).mp he).2
  intro p q
  rw [List.mem_append,ml,mk]
  constructor
  · rintro (⟨_,hu,r,f,_⟩|a)
    · exact ⟨f.edge,hu⟩
    exact ⟨a.link,a.up⟩
  rintro ⟨a,hu⟩
  rcases lead_or_last g a hu with b|b
  · obtain ⟨r,f,_⟩ := b.2
    exact .inl ⟨c.cover f,b⟩
  exact .inr b

/-- Euler's identity for the constructed triangulation, including a collinear chain.
In a generic direction every ascending edge either begins one triangle at
its lowest site, or is the unique last ascending edge at a nonmaximum site. -/
theorem Complete.euler (g : Regular S h) (c : Complete ts) (hs : S.Nonempty) :
    ts.length + (rim S).length + 2 = 2*S.card := by
  obtain ⟨d,u⟩ := direction S
  obtain ⟨l,hl,nl,ml⟩ := c.rising g u hs
  have hn : (l ++ l.map Prod.swap).Nodup := by
    refine List.nodup_append.mpr ⟨hl,hl.map Prod.swap_injective,?_⟩
    rintro ⟨p,q⟩ he _ he' rfl
    exact ((ml _ _).mp he).2.not_ge ((ml _ _).mp ((mem_flip _).mp he')).2.le
  have perm : (pool ts).Perm (l ++ l.map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup (c.simple g) hn).mpr
    rintro ⟨p,q⟩
    rw [List.mem_append,mem_flip,ml,ml,c.pool_iff g]
    constructor
    · intro e
      rcases lt_or_gt_of_ne (u _ e.left _ e.right e.ne) with hh|hh
      · exact .inl ⟨e,hh⟩
      exact .inr ⟨e.symm,hh⟩
    rintro (⟨e,_⟩|⟨e,_⟩)
    · exact e
    exact e.symm
  have hc := perm.length_eq
  rw [pool_length,List.length_append,List.length_map] at hc
  omega

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Pairing
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

def Sound (fs : List (Flag S h)) :=
  ∀ a ∈ fs, a.facet.exposed ∨ a.dir.swap ∈ fs.map Flag.dir

theorem Flag.ne (a : Flag S h) : a.dir.swap ≠ a.dir := by
  intro h
  exact a.cell.edge.ne.symm (congrArg Prod.fst h)

theorem pair_flags (g : Regular S h) (fs : List (Flag S h))
    (nod : (fs.map Flag.dir).Nodup) (hs : Sound fs) :
    ∃ l, Dual l ∧ (fs.map Flag.facet).Perm l := by
  cases fs with
  | nil => exact ⟨[],.nil,.nil⟩
  | cons a fs =>
    rw [List.map_cons,List.nodup_cons] at nod
    by_cases has : a.dir.swap ∈ fs.map Flag.dir
    · obtain ⟨b,hb,eq⟩ := List.mem_map.mp has
      obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hb
      have hp : (a::(s++b::t)).Perm (a::b::(s++t)) := List.Perm.cons _ List.perm_middle
      have hn := (hp.map Flag.dir).nodup_iff.mp (List.nodup_cons.mpr nod)
      simp only [List.map_cons,List.nodup_cons] at hn
      have hh : Sound (s++t) := by
        intro u hu
        have hx : u.dir ∈ (s++t).map Flag.dir := List.mem_map_of_mem hu
        rcases hs u (hp.mem_iff.mpr (by simp only [List.mem_cons]; exact .inr (.inr hu))) with h|h
        · exact .inl h
        right
        have he := (hp.map Flag.dir).mem_iff.mp h
        simp only [List.map_cons,List.mem_cons] at he
        rcases he with he|he|he
        · have e : b.dir=u.dir := by rw [eq,← he,Prod.swap_swap]
          exact False.elim (hn.2.1 (e.symm ▸ hx))
        · have e : a.dir=u.dir := Prod.swap_injective (eq.symm.trans he.symm)
          exact False.elim (hn.1 (List.mem_cons_of_mem _ (e.symm ▸ hx)))
        exact he
      obtain ⟨l,hl,perm⟩ := pair_flags g (s++t) hn.2.2 hh
      exact ⟨_,.across (a.across g b eq.symm) hl,
        (hp.map Flag.facet).trans (.cons _ (.cons _ perm))⟩
    have hex : a.facet.exposed := by
      rcases hs a (by simp) with h|h
      · exact h
      rw [List.map_cons,List.mem_cons] at h
      exact False.elim (has (h.resolve_left a.ne))
    have hh : Sound fs := by
      intro u hu
      rcases hs u (List.mem_cons_of_mem _ hu) with h|h
      · exact .inl h
      rw [List.map_cons,List.mem_cons] at h
      rcases h with h|h
      · exact False.elim (has (by rw [← h,Prod.swap_swap]; exact List.mem_map_of_mem hu))
      exact .inr h
    obtain ⟨l,hl,perm⟩ := pair_flags g fs nod.2 hh
    exact ⟨_,.border hex hl,.cons _ perm⟩
termination_by fs.length
decreasing_by all_goals subst_vars; simp_all only [List.length_cons,List.length_append]; omega

theorem acute_exposed {u v : ℂ} (hh : 0 < det u v) (hc : corner u v ≤ π/2) :
    0 ≤ -dot u v := by
  rw [← dot_cosine]
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (cos_nonneg_of_mem_Icc ⟨by linarith [(corner_pos hh),pi_pos],hc⟩)

def Ready (ts : List (Panel S h)) :=
  ∀ a ∈ ts, (a.q,a.p) ∉ arcs ts → a.t.X ≤ π/2

theorem Ready.test {ts : List (Panel S h)} (g : Regular S h) (n : (arcs ts).Nodup)
    (hready : Ready ts) : LocalTest (ts.map Panel.t) := by
  have eq : (ts.flatMap Panel.flags).map Flag.dir = arcs ts := by
    rw [List.map_flatMap]; rfl
  have hh : Sound (ts.flatMap Panel.flags) := by
    intro f hf
    rw [eq]
    obtain ⟨a,ha,hf⟩ := List.mem_flatMap.mp hf
    have s := a.t.sum
    have y : a.t.Y ≤ a.t.X := a.t.xy
    have z : a.t.Z ≤ a.t.X := a.t.xz
    have yp : 0 < a.t.Y := (corner_pos a.t.poswu)
    have zp : 0 < a.t.Z := (corner_pos a.t.pos)
    simp only [Panel.flags,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · apply or_iff_not_imp_right.mpr
      intro h
      have hx := acute_exposed a.t.posvw (hready a ha h)
      rw [a.veq,a.weq] at hx
      exact hx
    · left
      have hx := acute_exposed a.t.poswu (show a.t.Y ≤ π/2 by linarith)
      rw [a.weq,a.ueq] at hx
      exact hx
    left
    have hx := acute_exposed a.t.pos (show a.t.Z ≤ π/2 by linarith)
    rw [a.ueq,a.veq] at hx
    exact hx
  obtain ⟨l,hl,hp⟩ := pair_flags g _ (by rw [eq]; exact n) hh
  simp only [List.map_flatMap,Panel.facets] at hp
  rw [LocalTest,List.flatMap_map]
  exact ⟨l,hl,hp⟩

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Trimming
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

def graph (ts : List (Panel S h)) (w : List Arc) := arcs ts ++ w.map Prod.swap

structure Balanced (ts : List (Panel S h)) (w : List Arc) : Prop where
  unique : (graph ts w).Nodup
  flip : ∀ e ∈ graph ts w, e.swap ∈ graph ts w
  real : ∀ e ∈ graph ts w, Link S h e.1 e.2

variable {ts us : List (Panel S h)} {w v : List Arc}

theorem Complete.balanced (g : Regular S h) (a : Complete ts) :
    Balanced ts (rim S) :=
  ⟨a.simple g,fun ⟨_,_⟩ he => (a.pool_iff g).mpr ((a.pool_iff g).mp he).symm,
    fun ⟨_,_⟩ he => (a.pool_iff g).mp he⟩

theorem Balanced.on_rim (b : Balanced ts w) (he : (p,q) ∈ arcs ts)
    (hn : (q,p) ∉ arcs ts) : (p,q) ∈ w := by
  have hh : (q,p) ∈ graph ts w := b.flip _ (List.mem_append_left _ he)
  exact (mem_flip _).mp ((List.mem_append.mp hh).resolve_left hn)

theorem Balanced.side (b : Balanced ts w) (he : (p,q) ∈ w) : Link S h p q :=
  (b.real (q,p) (List.mem_append_right _ ((mem_flip _).mpr he))).symm

theorem Balanced.move (b : Balanced ts w) (ht : ts.Perm us) (hw : w.Perm v) :
    Balanced us v := by
  have hp : (graph ts w).Perm (graph us v) :=
    (ht.flatMap_right Panel.arcs).append (hw.map Prod.swap)
  exact ⟨hp.nodup_iff.mp b.unique,fun e he => hp.mem_iff.mp (b.flip _ (hp.mem_iff.mpr he)),
    fun e he => b.real _ (hp.mem_iff.mpr he)⟩

def splitAt (a : Panel S h) (l : List Arc) := (a.p,a.r)::(a.r,a.q)::l

/-- Removing a face deletes exactly one undirected edge. -/
theorem remove_perm (a : Panel S h) (ts : List (Panel S h)) (l : List Arc) :
    (graph (a::ts) ((a.p,a.q)::l)).Perm
      ((a.p,a.q)::(a.q,a.p)::graph ts (splitAt a l)) := by
  let s := arcs ts
  let k := l.map Prod.swap
  let x := (a.q,a.r)
  let y := (a.r,a.p)
  have h1 : (s ++ y::x::k).Perm (y::x::(s++k)) :=
    List.perm_middle.trans (.cons _ List.perm_middle)
  have h2 : (x::y::(s++k)).Perm (s ++ y::x::k) :=
    (List.Perm.swap _ _ _).trans h1.symm
  have h3 : (x::y::(s ++ (a.q,a.p)::k)).Perm
      ((a.q,a.p)::x::y::(s++k)) :=
    List.perm_middle (l₁:=x::y::s)
  exact .cons _ (h3.trans (.cons _ h2))

theorem Balanced.drop (a : Panel S h) (b : Balanced (a::ts) ((a.p,a.q)::w)) :
    Balanced ts (splitAt a w) := by
  have hp := remove_perm a ts w
  have hn := hp.nodup_iff.mp b.unique
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have sub (e : Arc) (he : e ∈ graph ts (splitAt a w)) :
      e ∈ graph (a::ts) ((a.p,a.q)::w) := hp.mem_iff.mpr (by simp [he])
  refine ⟨hn.2.2,?_,fun e he => b.real e (sub e he)⟩
  rintro ⟨p,q⟩ he
  have hh := hp.mem_iff.mp (b.flip _ (sub _ he))
  simp only [List.mem_cons,Prod.swap_prod_mk,Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hh
  · exact False.elim (hn.2.1 he)
  · exact False.elim (hn.1.2 he)
  exact hh

theorem prefix_rotate (a b : List ℂ) {ts out}
    (h : Snip (b++a) ts out) : Snip (a++b) ts out := by
  induction a generalizing b with
  | nil => simpa using h
  | cons x a ih =>
    have hh := ih (b++[x]) (by simpa using h)
    rw [← List.append_assoc] at hh
    rw [List.cons_append]
    generalize (a++b) = l at hh ⊢
    cases l with
    | nil => exact hh
    | cons u l => exact Snip.rotate hh

theorem split_vec (a : Panel S h) (l : List Arc) :
    (splitAt a l).map vec = (-a.t.w)::(-a.t.v)::l.map vec := by
  simp [splitAt,vec,a.weq,a.veq]

theorem cut_step (a : Panel S h) (x y : List Arc) {ts out}
    (hl : 2 ≤ (x++(a.p,a.q)::y).length) (hx : π/2 ≤ a.t.X)
    (hs : Snip ((splitAt a (y++x)).map vec) ts out) :
    Snip ((x++(a.p,a.q)::y).map vec) (a.t::ts) out := by
  rw [List.map_append]
  apply prefix_rotate
  rw [split_vec,List.map_append] at hs
  rw [List.map_cons,List.cons_append,show vec (a.p,a.q)=a.t.u from a.ueq.symm]
  have hn : (y.map vec ++ x.map vec).length ≥ 1 := by
    simp at hl ⊢; omega
  generalize (y.map vec ++ x.map vec) = l at hs hn ⊢
  cases l with
  | nil => simp at hn
  | cons u l => exact Snip.pop _ hx hs

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Reduction
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

theorem incoming (g : Regular S h) (hn : 2 ≤ S.card) {d : ℂ} (hd : Generic S d) :
    ∃ p q, (q,p) ∈ rim S ∧ dot d p < dot d q ∧ ∀ x ∈ S, dot d p ≤ dot d x := by
  classical
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hn
  obtain ⟨p,hp,hm⟩ := S.exists_min_image (dot d) ⟨x,hx⟩
  have up : ∃ r ∈ S, dot d p < dot d r := by
    by_cases e : p=x
    · exact ⟨y,hy,lt_of_le_of_ne (hm y hy) (hd _ hp _ hy (e.symm ▸ hne))⟩
    exact ⟨x,hx,lt_of_le_of_ne (hm x hx) (hd _ hp _ hx e)⟩
  obtain ⟨q,b⟩ := last_exists g hp up
  refine ⟨p,q,(rim_iff g).mpr ⟨b.link.symm,?_⟩,b.up,hm⟩
  rintro ⟨r,f⟩
  exact b.unused ⟨b.up,r,f,lt_of_le_of_ne (hm r f.third)
    (hd _ hp _ f.third f.cycle.cycle.edge.ne.symm)⟩

theorem rim_length (g : Regular S h) (hn : 2 ≤ S.card) : 2 ≤ (rim S).length := by
  obtain ⟨d,hd⟩ := direction S
  obtain ⟨p,q,hp,hu,_⟩ := incoming g hn hd
  have neg (x : ℂ) : dot (-d) x = -dot d x := by simp [dot]; ring
  have nd : Generic S (-d) := by
    intro p hp q hq hne
    rw [neg,neg,Ne,neg_inj]
    exact hd p hp q hq hne
  obtain ⟨x,y,hx,hv,_⟩ := incoming g hn nd
  rw [neg,neg] at hv
  have hne : (q,p) ≠ (y,x) := by
    intro e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    linarith
  have he : [(q,p),(y,x)].Nodup := by simp only [List.nodup_cons,List.mem_singleton,
    hne,List.not_mem_nil,List.nodup_nil,not_false_eq_true,and_self]
  exact he.length_le_of_subset (by simp [List.subset_def,hp,hx])

def Occupied (ts : List (Panel S h)) (w : List Arc) (p : ℂ) :=
  ∃ q, (p,q) ∈ graph ts w

theorem occupied_drop (a : Panel S h) {ts us : List (Panel S h)} {w v : List Arc}
    (pt : ts.Perm (a::us)) (pw : w.Perm ((a.p,a.q)::v)) (b : Balanced ts w)
    (hp : Occupied ts w p) : Occupied us (splitAt a v) p := by
  obtain ⟨q,hq⟩ := hp
  have he : (graph ts w).Perm (graph (a::us) ((a.p,a.q)::v)) :=
    (pt.flatMap_right Panel.arcs).append (pw.map Prod.swap)
  have hh := (he.trans (remove_perm a us v)).mem_iff.mp hq
  simp only [List.mem_cons,Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|h
  · exact ⟨a.r,(Balanced.drop a (b.move pt pw)).flip (a.r,a.p)
      (List.mem_append_right _ (by simp [splitAt]))⟩
  · exact ⟨a.r,List.mem_append_right _ (by simp [splitAt])⟩
  exact ⟨q,h⟩

structure Reduced (ts : List (Panel S h)) (w : List Arc)
    (cut kept : List (Panel S h)) (out : List Arc) : Prop where
  order : ts.Perm (cut++kept)
  changes : Snip (w.map vec) (cut.map Panel.t) (out.map vec)
  balance : Balanced kept out
  finished : Ready kept
  count : out.length=w.length+cut.length
  sites : ∀ p, Occupied ts w p → Occupied kept out p
  angles : ∀ a ∈ cut, π/2 ≤ a.t.X
  length : perimeter (out.map vec) = perimeter (w.map vec) +
    stretchSum (cut.map fun a => a.t.face)

variable {ts : List (Panel S h)} {w : List Arc}

theorem reduce (ts : List (Panel S h)) (w : List Arc) (b : Balanced ts w)
    (hl : 2 ≤ w.length) : ∃ cut kept out, Reduced ts w cut kept out := by
  by_cases hr : Ready ts
  · exact ⟨[],ts,w,.refl _,.done _,b,hr,by simp,fun _ h => h,by simp,by simp [stretchSum]⟩
  unfold Ready at hr
  push Not at hr
  obtain ⟨a,ha,hab,hx⟩ := hr
  have hu : (a.p,a.q) ∈ w := b.on_rim
    (List.mem_flatMap.mpr ⟨a,ha,by simp [Panel.arcs]⟩) hab
  obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp hu
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ha
  have pt : (s++a::t).Perm (a::(s++t)) := List.perm_middle
  have pw : (x++(a.p,a.q)::y).Perm ((a.p,a.q)::(y++x)) :=
    List.perm_middle.trans (.cons _ List.perm_append_comm)
  have hh := Balanced.drop a (b.move pt pw)
  obtain ⟨cut,kept,out,u⟩ := reduce (s++t) (splitAt a (y++x)) hh (by simp [splitAt])
  refine ⟨a::cut,kept,out,pt.trans (.cons _ u.order),cut_step a x y hl hx.le u.changes,
    u.balance,u.finished,?_,fun _ h => u.sites _ (occupied_drop a pt pw b h),?_,?_⟩
  · rw [u.count]
    simp [splitAt]; omega
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact hx.le
    exact u.angles _ h
  have per := ((pw.map vec).map fun z => ‖z‖).sum_eq
  change perimeter _ = perimeter _ at per
  rw [u.length,per,split_vec,List.map_cons,show vec (a.p,a.q)=a.t.u from a.ueq.symm,
    (a.t.remove _).2]
  simp only [stretchSum,List.map_cons,List.sum_cons]
  ring
termination_by ts.length
decreasing_by subst_vars; simp

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Geometric
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

def objective (S : Finset ℂ) := hullArea S + hullLength S + π

def tris (ts : List (Panel S h)) := ts.map fun a => a.t.face

theorem surface_eq (ts : List (Panel S h)) : surface ts = areaSum (tris ts) := by
  simp [surface,areaSum,tris,Function.comp_def]

theorem Balanced.length {ts : List (Panel S h)} {w} (hs : separated S)
    (b : Balanced ts w) : 2*(w.length:ℝ) ≤ perimeter (w.map vec) := by
  have aux : ∀ e ∈ w, 2 ≤ ‖vec e‖ := by
    rintro ⟨x,y⟩ he
    have l := b.side he
    simpa only [vec,dist_eq_norm] using hs y l.right x l.left l.ne.symm
  clear b
  induction w with
  | nil => simp [perimeter]
  | cons a w ih =>
    specialize ih (fun e he => aux _ (List.mem_cons_of_mem _ he))
    have ha := aux a (by simp)
    simp only [perimeter,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one] at ih ⊢
    linarith

theorem removal_price (ts : List (Panel S h)) (ha : ∀ a ∈ ts, π/2 ≤ a.t.X) :
    stretchSum (tris ts) ≤ surface ts ∧ (surface ts ≤ stretchSum (tris ts) → ts=[]) := by
  induction ts with
  | nil => simp [surface,stretchSum,tris]
  | cons a l ih =>
    specialize ih (fun e he => ha _ (List.mem_cons_of_mem _ he))
    have hx := a.t.face.trim_cost (ha a (by simp))
    have hh := mul_pos (show 0 < β by linarith [beta_bounds.1])
      (sub_pos.mpr a.t.face.xpi)
    have hl : stretchSum (tris (a::l)) < surface (a::l) := by
      simp only [tris,surface,stretchSum,List.map_cons,List.sum_cons] at ih ⊢
      linarith [ih.1]
    exact ⟨hl.le,fun h => False.elim (hl.not_ge h)⟩

theorem pure_faces {fs : List Face} (h : Paired fs)
    (ha : areaSum fs ≤ (fs.length:ℝ)*√3) : ∀ a ∈ fs, a.Equi := by
  have hb : 0 < β := by linarith [beta_bounds.1]
  have hz : errSum fs ≤ 0 := nonpos_of_mul_nonpos_right (by linarith [grouped_area h]) hb
  have hs := face_slack h (ha.trans (le_add_of_nonneg_right
    (mul_nonneg hb.le (err_nonneg fs))))
  intro a hmem
  rcases hs a hmem with he|he
  · exact he
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hmem
  rw [show errSum (u++a::v)=errSum u+(a.dev+errSum v) by simp [errSum]] at hz
  have h1 : a.x-π/3 ≤ a.dev := le_max_left _ _
  linarith [err_nonneg u,err_nonneg v,pi_pos,he.1]

variable {ts kept cut : List (Panel S h)} {w out : List Arc}

theorem Reduced.paired (g : Regular S h) (r : Reduced ts w cut kept out) :
    Paired (tris kept) := by
  have hh := (r.finished.test g (List.nodup_append.mp r.balance.unique).1).paired
  simpa only [tris,List.map_map,Function.comp_def] using hh

theorem Reduced.euler (g : Regular S h) (c : Complete ts) (hn : S.Nonempty)
    (hw : w.Perm (rim S)) (r : Reduced ts w cut kept out) :
    kept.length+out.length+2=2*S.card := by
  have ht := r.order.length_eq
  rw [List.length_append] at ht
  rw [r.count,hw.length_eq]
  have := c.euler g hn
  omega

theorem Reduced.identity (g : Regular S h) (c : Complete ts) (hw : w.Perm (rim S))
    (r : Reduced ts w cut kept out) :
    objective S = areaSum (tris kept) + perimeter (out.map vec) +
      (surface cut - stretchSum (tris cut)) + π := by
  have ha : surface ts = surface cut + surface kept := by
    have h1 := (r.order.map fun a => a.t.face.area).sum_eq
    rw [List.map_append,List.sum_append] at h1
    exact h1
  have hp : hullLength S = perimeter (w.map vec) :=
    ((hw.symm.map vec).map fun z => ‖z‖).sum_eq
  rw [objective,c.area g,ha,hp,r.length,surface_eq kept]
  unfold tris
  ring

/-- The lower bound including an explicit angular error and the strict
price of removing any triangle. No fan, paving or angle sorting is assumed. -/
theorem Reduced.estimate (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : S.Nonempty) (hw : w.Perm (rim S)) (r : Reduced ts w cut kept out) :
    candidate S.card out.length + π + β * errSum (tris kept) +
      (surface cut - stretchSum (tris cut)) ≤ objective S := by
  rw [r.identity g c hw]
  have hr : ((tris kept).length:ℝ)+out.length+2=2*(S.card:ℝ) := by
    rw [tris,List.length_map]
    exact_mod_cast r.euler g c hn hw
  unfold candidate alpha
  linarith [grouped_area (r.paired g),r.balance.length hs,congrArg (fun x => x*√3) hr]

def Ideal (ts : List (Panel S h)) (k : ℕ) :=
  (rim S).length=k ∧ hullLength S=2*(k:ℝ) ∧ ∀ a ∈ ts, unitTriangle a.t

theorem Reduced.lower (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : S.Nonempty) (hw : w.Perm (rim S)) (r : Reduced ts w cut kept out)
    {k : ℕ} (hk : k ≤ out.length) :
    candidate S.card k + π ≤ objective S ∧
    (objective S ≤ candidate S.card k + π → cut=[] ∧ Ideal ts k) := by
  have hl := r.estimate g c hs hn hw
  have hm := candidate_mono S.card hk
  have ht := removal_price cut r.angles
  have he := mul_nonneg (show 0 ≤ β by linarith [beta_bounds.1]) (err_nonneg (tris kept))
  refine ⟨by linarith [ht.1],?_⟩
  intro ho
  have hc : cut=[] := ht.2 (by linarith)
  have len : out.length=k := by
    by_contra hne
    have hlt : (k:ℝ) < out.length := by exact_mod_cast lt_of_le_of_ne hk (Ne.symm hne)
    unfold candidate at ho hl
    linarith [mul_lt_mul_of_pos_left hlt alpha_pos,ht.1]
  have hlen : (rim S).length=k := by
    have := r.count
    rw [hc,hw.length_eq] at this
    simpa using this.symm.trans len
  have hp := r.balance.length hs
  have hb := r.euler g c hn hw
  rw [len] at hp hb
  have hr : ((tris kept).length:ℝ)+k+2=2*(S.card:ℝ) := by
    rw [tris,List.length_map]; exact_mod_cast hb
  have hcand : candidate S.card k = (tris kept).length*√3 + 2*(k:ℝ) := by
    unfold candidate alpha
    linarith [congrArg (fun x => x*√3) hr]
  rw [r.identity g c hw,hcand] at ho
  have heq := pure_faces (r.paired g) (by linarith [ht.1])
  have hper : perimeter (out.map vec)=2*(k:ℝ) := by
    linarith [ht.1,grouped_area (r.paired g)]
  have hl' := r.length
  rw [hc] at hl'
  simp only [stretchSum,List.map_nil,List.sum_nil,add_zero] at hl'
  refine ⟨hc,hlen,?_,?_⟩
  · rw [hullLength,← hper,hl']
    exact ((hw.symm.map vec).map fun z => ‖z‖).sum_eq
  intro a ha
  have hmem := r.order.mem_iff.mp ha
  rw [hc,List.nil_append] at hmem
  exact a.t.sharp.mp (heq _ (List.mem_map.mpr ⟨a,hmem,rfl⟩))

end GroemerDisks.Plane.Net
end

-- GroemerDisks.BoundaryBound
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

/-- The equality case is described by the original hull length and a
triangulation by equilateral triangles of side 2, possibly empty. -/
def UnitMesh (S : Finset ℂ) (k : ℕ) : Prop :=
  ∃ (h : Height) (ts : List (Panel S h)), Regular S h ∧ Complete ts ∧ Ideal ts k

theorem UnitMesh.value {k : ℕ} (hn : S.Nonempty) (hm : UnitMesh S k) :
    objective S = candidate S.card k + π := by
  obtain ⟨h,ts,g,c,hl,hp,ht⟩ := hm
  have count := c.euler g hn
  rw [hl] at count
  have eq : (ts.length:ℝ)+k+2=2*(S.card:ℝ) := by exact_mod_cast count
  have surf : surface ts = ts.length*√3 := by
    clear eq c count
    induction ts with
    | nil => simp [surface]
    | cons a ts ih =>
      have e := a.t.sharp.mpr (ht a (by simp))
      have ha : a.t.face.area=√3 := by
        rw [Face.area,e.1,e.2.2.2.2.1,e.2.2.2.2.2,sin_pi_div_three]
        ring
      specialize ih (fun b hb => ht b (List.mem_cons_of_mem _ hb))
      simp only [surface,List.map_cons,List.sum_cons,ha,List.length_cons,Nat.cast_add,
        Nat.cast_one] at ih ⊢
      linarith
  rw [objective,c.area g,hp,surf]
  unfold candidate alpha
  linarith [congrArg (fun x => x*√3) eq]

/-- An unconditional construction theorem for separated Euclidean sites.
One can prescribe any enumeration of the elementary directed hull segments. -/
theorem construct (hs : separated S) (hn : 2 ≤ S.card) {w : List Arc}
    (hw : w.Perm (rim S)) :
    ∃ (h : Height) (ts cut kept : List (Panel S h)) (out : List Arc),
      Regular S h ∧ Complete ts ∧ Reduced ts w cut kept out ∧
      LocalTest (kept.map Panel.t) ∧ kept.length+out.length+2=2*S.card := by
  obtain ⟨h,g⟩ := regular_exists S
  obtain ⟨ts,c⟩ := panels_exist g hs
  obtain ⟨cut,kept,out,r⟩ := reduce ts w ((c.balanced g).move (.refl _) hw.symm)
    (by rw [hw.length_eq]; exact rim_length g hn)
  have he := r.euler g c (Finset.card_pos.mp (by omega)) hw
  exact ⟨h,ts,cut,kept,out,g,c,r,
    r.finished.test g (List.nodup_append.mp r.balance.unique).1,he⟩

/-- A bound with a complete equality test, valid for every separated point
set, for any target step count no larger than the elementary hull count. -/
theorem boundary_bound (hs : separated S) (hn : 2 ≤ S.card) {k : ℕ}
    (hk : k ≤ (rim S).length) :
    candidate S.card k + π ≤ objective S ∧
    (objective S = candidate S.card k + π ↔ UnitMesh S k) := by
  have hu := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨_,_,_,_,_,g,c,r,_⟩ := construct hs hn (.refl _)
  obtain ⟨a,b⟩ := r.lower g c hs hu (.refl _) (by rw [r.count]; omega : k ≤ _)
  exact ⟨a,fun he => ⟨_,_,g,c,(b he.le).2⟩,UnitMesh.value hu⟩

theorem target (hs : separated S) (hn : 2 ≤ S.card)
    (hk : bestSteps S.card ≤ (rim S).length) :
    candidate S.card (bestSteps S.card) + π ≤ objective S ∧
    (objective S = candidate S.card (bestSteps S.card) + π ↔ UnitMesh S (bestSteps S.card)) :=
  boundary_bound hs hn hk

/-- Even if the original hull is short, a single forced removal can suffice. -/
theorem near_miss (hs : separated S) (hn : 2 ≤ S.card)
    {ts cut kept : List (Panel S h)} {out : List Arc}
    (g : Regular S h) (c : Complete ts) (r : Reduced ts (rim S) cut kept out)
    {k : ℕ} (hc : objective S ≤ candidate S.card k + π) :
    (rim S).length+cut.length < k ∨ (cut=[] ∧ Ideal ts k) := by
  rcases lt_or_ge out.length k with a|a
  · exact .inl (r.count ▸ a)
  exact .inr ((r.lower g c hs (Finset.card_pos.mp (by omega)) (.refl _) a).2 hc)

theorem first_value : candidate 121 37=74+203*√3 := by
  norm_num [candidate,alpha]; ring

theorem first_boundary (hs : separated S) (hn : S.card=121)
    (hb : 37 ≤ (rim S).length) :
    74+203*√3+π ≤ objective S ∧
    (objective S = 74+203*√3+π ↔ UnitMesh S 37) := by
  have hh := boundary_bound hs (by omega) hb
  rw [hn,first_value] at hh
  exact hh

/-- A strict improvement over the 121-disk candidate would require at most
36 sides even after every exposed obtuse face has been removed. -/
theorem first_obstruction (hs : separated S) (hn : S.card=121)
    (hc : objective S < 74+203*√3+π)
    {ts cut kept : List (Panel S h)} {out : List Arc} (g : Regular S h)
    (c : Complete ts) (r : Reduced ts (rim S) cut kept out) :
    (rim S).length + cut.length ≤ 36 := by
  by_contra! hlt
  have hle := (r.lower g c hs (Finset.card_pos.mp (by omega)) (.refl _)
    (show 37 ≤ out.length by rw [r.count]; omega)).1
  rw [hn,first_value] at hle
  exact hc.not_ge hle

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Interior
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {ts kept cut : List (Panel S h)} {w out : List Arc} {x : ℂ}

theorem Complete.occupied (g : Regular S h) (c : Complete ts) (hn : 2 ≤ S.card)
    (hp : p ∈ S) : Occupied ts (rim S) p := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hn
  have ex : ∃ z ∈ S, p ≠ z := by
    by_cases e : p=x
    · exact ⟨y,hy,e.symm ▸ hne⟩
    exact ⟨x,hx,e⟩
  obtain ⟨z,hz,hpz⟩ := ex
  obtain ⟨q,e,_⟩ := g.ascend hp (z-p) ⟨z,hz,len_pos hpz⟩
  exact ⟨q,(c.pool_iff g).mpr e⟩

theorem Balanced.sum (b : Balanced ts w) {A : Type} [AddCommMonoid A] (f : Arc → A) :
    ((graph ts w).map f).sum = ((graph ts w).map (fun e => f e.swap)).sum := by
  have hp : (graph ts w).Perm ((graph ts w).map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup b.unique (b.unique.map Prod.swap_injective)).mpr
    rintro ⟨p,q⟩
    rw [mem_flip]
    exact ⟨b.flip _,b.flip _⟩
  simpa only [List.map_map,Function.comp_def] using (hp.map f).sum_eq

theorem arc_ends (ts : List (Panel S h)) {A : Type} [AddCommMonoid A] (f : ℂ → A) :
    ((arcs ts).map fun e => f e.1).sum = ((arcs ts).map fun e => f e.2).sum := by
  induction ts with
  | nil => rfl
  | cons a l ih =>
    simp only [arcs_cons,Panel.arcs,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,ih]
    ac_rfl

theorem Balanced.ends (b : Balanced ts w) :
    (w.map Prod.fst).Perm (w.map Prod.snd) := by
  classical
  have hh (z : ℂ) : (w.map Prod.fst).count z = (w.map Prod.snd).count z := by
    let f := fun x : ℂ => if z=x then 1 else (0:ℕ)
    have count (l : List Arc) (k : Arc → ℂ) :
        (l.map k).count z = (l.map fun e => f (k e)).sum := by
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons,List.count_cons,ih,List.map_cons,List.sum_cons]
        by_cases e : z=k a
        · simp [f,e,add_comm]
        simp [f,e,Ne.symm e]
    have h1 := b.sum (fun e => f e.1)
    simp only [graph,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      Prod.fst_swap,Prod.snd_swap] at h1
    rw [arc_ends ts f] at h1
    rw [count,count]
    exact (Nat.add_left_cancel h1).symm
  exact List.perm_iff_count.mpr hh

def interior (S : Finset ℂ) (w : List Arc) : Finset ℂ := by
  classical
  exact S \ (w.map Prod.fst).toFinset

theorem inside_iff : x ∈ interior S w ↔ x ∈ S ∧ x ∉ w.map Prod.fst := by
  classical
  simp [interior]

theorem interior_size (b : Balanced ts w) :
    S.card ≤ (interior S w).card + w.length ∧ (interior S w).card ≤ S.card := by
  classical
  have sub : (w.map Prod.fst).toFinset ⊆ S := by
    intro z hz
    obtain ⟨⟨x,y⟩,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact (b.side he).left
  have hh := Finset.card_sdiff_add_card_eq_card sub
  have hc := (w.map Prod.fst).toFinset_card_le
  rw [List.length_map] at hc
  unfold interior
  omega

theorem interior_fan (b : Balanced ts w) (hi : x ∈ interior S w)
    (ho : Occupied ts w x) : ∃ q, (x,q) ∈ arcs ts := by
  obtain ⟨q,hq⟩ := ho
  refine ⟨q,(List.mem_append.mp hq).resolve_right ?_⟩
  intro hh
  exact (inside_iff.mp hi).2 (b.ends.mem_iff.mpr
    (List.mem_map.mpr ⟨(q,x),(mem_flip _).mp hh,rfl⟩))

theorem interior_sum (b : Balanced ts w) (hi : x ∈ interior S w)
    {A : Type} [AddCommMonoid A] (f : Arc → A) (hf : ∀ e : Arc, e.1 ≠ x → f e=0) :
    ((arcs ts).map f).sum = ((arcs ts).map fun e => f e.swap).sum := by
  have h1 := b.sum f
  have no := (inside_iff.mp hi).2
  have no' := mt b.ends.mem_iff.mpr no
  have hz (k : Arc → Arc) (hn : x ∉ w.map (fun e => (k e).1)) :
      (w.map (fun e => f (k e))).sum=0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
    exact hf _ (fun hh => hn (List.mem_map.mpr ⟨e,he,hh⟩))
  simp only [graph,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    Prod.swap_swap] at h1
  rw [hz Prod.swap no',show (w.map f).sum=0 from hz id no,add_zero,add_zero] at h1
  exact h1

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Star
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

open scoped Classical

def markAt (x z : ℂ) (t : ℝ) := if z=x then t else 0

def angleAt (x : ℂ) (a : Panel S h) :=
  markAt x a.p a.t.Y + markAt x a.q a.t.Z + markAt x a.r a.t.X

def headAt (x : ℂ) (e : Arc) : Angle :=
  if e.1=x then (vec e).arg else 0

theorem corner_class (u v : ℂ) (hu : 2 ≤ ‖u‖) (hv : 2 ≤ ‖v‖) :
    (corner u v : Angle) = ((-u).arg : Angle) - v.arg := by
  have hn : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have hm : v ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [corner,Angle.coe_sub,turn_class hn hm,Complex.arg_neg_coe_angle hn]
  abel

theorem contribution (x p q r : ℂ) (hp : 2 ≤ ‖p-r‖) (hq : 2 ≤ ‖q-p‖) :
    (markAt x p (corner (p-r) (q-p)) : Angle) =
      headAt x (p,r) - headAt x (p,q) := by
  by_cases he : p=x
  · simp only [markAt,headAt,he,ite_true,vec]
    subst p
    rw [corner_class _ _ hp hq,neg_sub]
  simp [markAt,headAt,he]

theorem Panel.contribution (x : ℂ) (a : Panel S h) :
    (angleAt x a : Angle) + (a.arcs.map (headAt x)).sum =
      (a.arcs.map fun e => headAt x e.swap).sum := by
  have hu := a.t.su
  have hv := a.t.sv
  have hw := a.t.sw
  rw [a.ueq] at hu
  rw [a.veq] at hv
  rw [a.weq] at hw
  simp only [angleAt,Tri.X,Tri.Y,Tri.Z,a.ueq,a.veq,a.weq,Angle.coe_add,
    Net.contribution x _ _ _ hw hu,Net.contribution x _ _ _ hu hv,
    Net.contribution x _ _ _ hv hw,arcs,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Prod.swap_prod_mk]
  abel

theorem angle_class (x : ℂ) (ts : List (Panel S h)) :
    (((ts.map (angleAt x)).sum : ℝ) : Angle) + ((arcs ts).map (headAt x)).sum =
      ((arcs ts).map fun e => headAt x e.swap).sum := by
  induction ts with
  | nil => simp [arcs]
  | cons a l ih =>
    rw [arcs_cons,List.map_append,List.sum_append,List.map_append,List.sum_append,
      ← a.contribution x,← ih,List.map_cons,List.sum_cons,Angle.coe_add]
    abel

theorem angle_nonneg (x : ℂ) (a : Panel S h) : 0 ≤ angleAt x a := by
  have hx : 0 < a.t.X := corner_pos a.t.posvw
  have hy : 0 < a.t.Y := corner_pos a.t.poswu
  have hz : 0 < a.t.Z := corner_pos a.t.pos
  unfold angleAt markAt
  split_ifs <;> linarith

theorem angle_positive {x q : ℂ} {ts : List (Panel S h)} (he : (x,q) ∈ arcs ts) :
    0 < (ts.map (angleAt x)).sum := by
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
  have hp : 0 < angleAt x a := by
    have hx : 0 < a.t.X := corner_pos a.t.posvw
    have hy : 0 < a.t.Y := corner_pos a.t.poswu
    have hz : 0 < a.t.Z := corner_pos a.t.pos
    simp only [Panel.arcs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
    unfold angleAt markAt
    rcases hm with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only [ite_true] <;> split_ifs <;> linarith
  have nn (l : List (Panel S h)) : 0 ≤ (l.map (angleAt x)).sum :=
    List.sum_nonneg (by
      intro y h
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      exact angle_nonneg _ _)
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ha
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  linarith [nn s,nn t]

/-- A nonempty interior star carries a positive integral number of full
turns. This only uses the paired incident directions at this vertex. -/
theorem full_turn {ts : List (Panel S h)} {w : List Arc} (b : Balanced ts w)
    {x : ℂ} (hi : x ∈ interior S w) (ho : Occupied ts w x) :
    2*π ≤ (ts.map (angleAt x)).sum := by
  obtain ⟨q,hq⟩ := interior_fan b hi ho
  have he := angle_class x ts
  rw [← interior_sum b hi (headAt x) (fun e hn => by simp [headAt,hn])] at he
  have hz : (((ts.map (angleAt x)).sum : ℝ) : Angle)=0 :=
    add_right_cancel (he.trans (zero_add _).symm)
  obtain ⟨n,hn⟩ := Angle.coe_eq_zero_iff.mp hz
  rw [zsmul_eq_mul] at hn
  have hp := angle_positive hq
  rw [← hn] at hp ⊢
  have hpos : 0 < (n:ℝ) := pos_of_mul_pos_left hp (by positivity)
  have hn' : (0:ℤ) < n := by exact_mod_cast hpos
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show (1:ℤ) ≤ n by omega))

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Curvature
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

open scoped Classical

def hits (A B : Finset ℂ) (l : List Arc) :=
  (l.filter fun e => decide (e.1 ∈ A ∧ e.2 ∈ B)).length

theorem hits_append (A B : Finset ℂ) (l k : List Arc) :
    hits A B (l++k) = hits A B l + hits A B k := by
  simp only [hits,List.filter_append,List.length_append]

variable {ts : List (Panel S h)} {w : List Arc}

theorem hits_max (b : Balanced ts w) {A B : Finset ℂ} (sub : A ⊆ B) :
    hits A B (arcs ts) + A.card ≤ A.card * B.card := by
  let l := (arcs ts).filter fun e => decide (e.1 ∈ A ∧ e.2 ∈ B)
  let diag := A.toList.map (fun x => (x,x))
  have he {e : Arc} (hh : e ∈ l) : e ∈ arcs ts ∧ e.1 ∈ A ∧ e.2 ∈ B := by
    simpa only [l,List.mem_filter,decide_eq_true_eq] using hh
  have hn : (l++diag).Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_append.mp b.unique).1.filter _,
      (nodup_toList A).map (fun _ _ e => congrArg Prod.fst e),?_⟩
    rintro e hl _ hd rfl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
    exact (b.real _ (List.mem_append_left _ (he hl).1)).ne rfl
  have hh : l++diag ⊆ (A ×ˢ B).toList := by
    intro e hl
    rw [mem_toList,mem_product]
    rcases List.mem_append.mp hl with h|h
    · exact (he h).2
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨mem_toList.mp hx,sub (mem_toList.mp hx)⟩
  simpa only [hits,l,List.length_append,diag,List.length_map,length_toList,card_product] using
    hn.length_le_of_subset hh

theorem Panel.incidence (a : Panel S h) (A : Finset ℂ) :
    2*hits A S a.arcs ≤ 3+hits A A a.arcs := by
  by_cases hp : a.p ∈ A <;> by_cases hq : a.q ∈ A <;> by_cases hr : a.r ∈ A <;>
    simp [hits,arcs,hp,hq,hr,a.cell.first,a.cell.second,a.cell.third]

theorem hit_twice (ts : List (Panel S h)) (A : Finset ℂ) :
    2*hits A S (arcs ts) ≤ 3*ts.length+hits A A (arcs ts) := by
  induction ts with
  | nil => simp [hits,arcs]
  | cons a l ih =>
    rw [arcs_cons,hits_append,hits_append,List.length_cons]
    have := a.incidence A
    omega

theorem Panel.mark_estimate (a : Panel S h) (A : Finset ℂ) :
    (∑ x ∈ A, angleAt x a) ≤ hits A S a.arcs * (π/3) + a.t.face.dev := by
  have hx := a.t.face.dev_eq
  rw [show a.t.face.x=a.t.X from rfl,
      show a.t.face.y=max a.t.Y a.t.Z from rfl,show a.t.face.z=min a.t.Y a.t.Z from rfl] at hx
  have hsum := a.t.sum
  have hp : |a.t.X-π/3| ≤ a.t.face.dev := hx.symm ▸ le_max_left _ _
  have hq : |a.t.Y-π/3| ≤ a.t.face.dev ∧ |a.t.Z-π/3| ≤ a.t.face.dev := by
    rw [hx]
    rcases le_total a.t.Y a.t.Z with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact ⟨le_max_of_le_right (le_max_right ..),le_max_of_le_right (le_max_left ..)⟩
    rw [min_eq_right h,max_eq_left h]
    exact ⟨le_max_of_le_right (le_max_left ..),le_max_of_le_right (le_max_right ..)⟩
  simp only [abs_le] at hp hq
  simp only [angleAt,markAt,Finset.sum_add_distrib,Finset.sum_ite_eq]
  by_cases ha : a.p ∈ A <;> by_cases hb : a.q ∈ A <;> by_cases hc : a.r ∈ A <;>
    simp [hits,arcs,ha,hb,hc,a.cell.first,a.cell.second,a.cell.third] <;> linarith

theorem marked_sum (ts : List (Panel S h)) (A : Finset ℂ) :
    (∑ x ∈ A, (ts.map (angleAt x)).sum) ≤
      hits A S (arcs ts) * (π/3) + errSum (tris ts) := by
  induction ts with
  | nil => simp [tris,arcs,errSum,hits]
  | cons a ts ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,arcs_cons,hits_append,
      Nat.cast_add,tris,errSum] at ih ⊢
    linarith [a.mark_estimate A]

theorem curvature (b : Balanced ts w) (oc : ∀ x ∈ S, Occupied ts w x)
    {A : Finset ℂ} (ha : A ⊆ interior S w) :
    6*(A.card:ℝ) * (π/3) ≤ hits A S (arcs ts) * (π/3) + errSum (tris ts) := by
  have hh := Finset.sum_le_sum (s:=A) (fun x hx =>
    full_turn b (ha hx) (oc x (inside_iff.mp (ha hx)).1))
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  exact le_trans (by linarith : 6*(A.card:ℝ)*(π/3) ≤ (∑ x ∈ A, (ts.map (angleAt x)).sum))
    (marked_sum ts A)

end GroemerDisks.Plane.Net
end

-- GroemerDisks.SmallSets
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {ts kept cut : List (Panel S h)} {out : List Arc}

/-- A numerical obstruction for any proposed lower-bound violation, using
any subset of sites that remain interior after the removals. -/
theorem Reduced.obstruction (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : 2 ≤ S.card) (r : Reduced ts (rim S) cut kept out)
    {k : ℕ} (hc : objective S ≤ candidate S.card k + π) {A : Finset ℂ}
    (ha : A ⊆ interior S out) :
    out.length + 12*A.card ≤ k + 2*hits A S (arcs kept) := by
  have hb := r.estimate g c hs (Finset.card_pos.mp (by omega)) (.refl _)
  have hs0 := (removal_price cut r.angles).1
  have ho := fun x hx => r.sites x (c.occupied g hn hx)
  have ht := mul_le_mul_of_nonneg_left (curvature r.balance ho ha)
    (show 0 ≤ β by linarith [beta_bounds.1])
  have hpi (x : ℝ) : β * (x*(π/3)) = 2*alpha*x := by
    unfold alpha
    linarith [congrArg (· * x) beta_pi]
  rw [mul_add,hpi,hpi] at ht
  have he : (out.length:ℝ)+12*A.card ≤ (k:ℝ)+2*hits A S (arcs kept) := by
    apply le_of_mul_le_mul_left _ alpha_pos
    unfold candidate at hb hc
    linarith
  exact_mod_cast he

/-- The test in terms of four integer counts. Here m is the number of
interior sites, and D counts the directed triangle sides from these sites. -/
theorem small_count {n b t m D k : ℕ}
    (hb : 2 ≤ b) (hs : n ≤ m+b) (hm : m ≤ n) (hn : 2 ≤ n) (hu : n ≤ 7)
    (he : t+b+2=2*n) (hd : D+m ≤ m*n) (hp : 2*D+m ≤ 3*t+m*m)
    (hk : k ≤ n) (hx : n=7 → k ≤ 6) (hc : b+12*m ≤ k+2*D) :
    k ≤ b := by
  rcases lt_or_eq_of_le hu with hl|rfl
  · have h : m*n ≤ 6*m := by nlinarith
    omega
  have : k ≤ 6 := hx rfl
  have hm' : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 := by omega
  rcases hm' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem small_steps {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 7) :
    bestSteps n ≤ n ∧ (n=7 → bestSteps n ≤ 6) := by
  have low := (threshold_bounds hn).1
  have lt : threshold n ≤ 6 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show 9 ≤ threshold n+2 by omega) 2
    omega
  have le : threshold n ≤ n := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show n+3 ≤ threshold n+2 by omega) 2
    have hsq : 12*n ≤ (n+3)^2+3 := by
      rcases show n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 by omega with
        rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    omega
  have h0 : (threshold n + 3)^2 + 3 < 12*n+18 := by nlinarith
  have h1 : ¬Exceptional n (threshold n) := by
    rintro ⟨j,m,he⟩
    have hh : 9 ≤ 9^(j+1) := by
      rw [pow_succ]
      have : 0 < (9:ℕ)^j := by positivity
      omega
    have he' := Nat.mul_le_mul hh (show 2 ≤ 3*m+2 by omega)
    omega
  rw [bestSteps,ite_eq_right h1]
  exact ⟨le,fun _ => lt⟩

/-- A theorem on finite point sets, without any input drawing, construction
or restrictions on the hull. Equality is an iff in the same setting. -/
theorem through_seven (hs : separated S) (hn : 2 ≤ S.card) (hu : S.card ≤ 7) :
    candidate S.card (bestSteps S.card) + π ≤ objective S ∧
    (objective S = candidate S.card (bestSteps S.card) + π ↔ UnitMesh S (bestSteps S.card)) := by
  have hne := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨h,ts,cut,kept,out,g,c,r,_,he⟩ := construct hs hn (.refl _)
  rcases lt_or_ge (candidate S.card (bestSteps S.card) + π) (objective S) with hlt|hc
  · exact ⟨hlt.le,fun h => False.elim (hlt.ne' h),UnitMesh.value hne⟩
  let A := interior S out
  have ha : A ⊆ S := fun _ h => (inside_iff.mp h).1
  have hd := hits_max r.balance ha
  have hp := hits_max r.balance (Finset.Subset.refl A)
  have hx := hit_twice kept A
  have hcost := r.obstruction g c hs hn hc (Finset.Subset.refl A)
  obtain ⟨hm,hm'⟩ := interior_size r.balance
  obtain ⟨hk,hk'⟩ := small_steps hn hu
  have hb : 2 ≤ out.length := by rw [r.count]; have := rim_length g hn; omega
  have le := small_count hb hm hm' hn hu he hd (by dsimp [A] at *; omega) hk hk' hcost
  obtain ⟨a,b⟩ := r.lower g c hs hne (.refl _) le
  exact ⟨a,fun h => ⟨_,ts,g,c,(b h.le).2⟩,UnitMesh.value hne⟩

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Restriction
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {A : Finset ℂ} {ts : List (Panel S h)} {w : List Arc}

theorem Regular.restrict (g : Regular S h) (ha : A ⊆ S) : Regular A h where
  strict := fun p hp x hx => g.strict p (ha hp) x (ha hx)
  generic := fun p hp q hq r hr x hx => g.generic p (ha hp) q (ha hq) r (ha hr) x (ha hx)
  preserve := fun p hp q hq r hr x hx => g.preserve p (ha hp) q (ha hq) r (ha hr) x (ha hx)

theorem Link.restrict (e : Link S h p q) (ha : A ⊆ S) (hp : p ∈ A) (hq : q ∈ A) :
    Link A h p q := by
  obtain ⟨z,hz,he⟩ := e.witness
  exact ⟨hp,hq,e.ne,z,fun x hx => hz x (ha hx),he⟩

theorem line_zero {x y z : ℂ} (ne : p ≠ q) (hx : orient p q x=0)
    (hy : orient p q y=0) (hz : orient p q z=0) : orient x y z=0 := by
  apply (mul_eq_zero.mp (show dot (q-p) (q-p)*orient x y z=0 from ?_)).resolve_left
    (len_pos ne).ne'
  simp only [dot,orient,det,Complex.sub_re,Complex.sub_im] at *
  linear_combination ((q.re-p.re)*(z.re-y.re)+(q.im-p.im)*(z.im-y.im))*hx +
    ((q.re-p.re)*(x.re-z.re)+(q.im-p.im)*(x.im-z.im))*hy +
    ((q.re-p.re)*(y.re-x.re)+(q.im-p.im)*(y.im-x.im))*hz

theorem rim_three (g : Regular S h) (c : Complete ts) (hn : 3 ≤ S.card) :
    3 ≤ (rim S).length := by
  by_contra! ht
  have hl := rim_length g (by omega)
  have cnt := c.euler g (Finset.card_pos.mp (by omega))
  have ht' : 0 < ts.length := by omega
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp ht'
  have aux : ∃ p q r s, rim S=[(p,q),(r,s)] := by
    generalize rim S = l at ht hl ⊢
    cases l with
    | nil => simp at hl
    | cons e l =>
      obtain ⟨p,q⟩ := e
      cases l with
      | nil => simp at hl
      | cons f l =>
        obtain ⟨r,s⟩ := f
        cases l with
        | nil => exact ⟨_,_,_,_,rfl⟩
        | cons => simp at ht; omega
  obtain ⟨p,q,r,s,eq⟩ := aux
  have b := (c.balanced g).ends
  have e : HullSide S p q := mem_rim.mp (by simp [eq])
  have f : HullSide S r s := mem_rim.mp (by simp [eq])
  rw [eq] at b
  have h1 := b.mem_iff.mp (show p ∈ [(p,q),(r,s)].map Prod.fst by simp)
  have h2 := b.mem_iff.mpr (show q ∈ [(p,q),(r,s)].map Prod.snd by simp)
  simp [e.ne] at h1
  simp [e.ne.symm] at h2
  subst r s
  have line : ∀ x ∈ S, orient p q x=0 := by
    intro x hx
    have hh := f.side _ hx
    rw [reverse] at hh
    exact le_antisymm (neg_nonneg.mp hh) (e.side _ hx)
  exact a.cell.pos.ne' (line_zero e.ne (line _ a.cell.first)
    (line _ a.cell.second) (line _ a.cell.third))

/-- An induced subgraph sits in the regular triangulation of its own
site set. Its directed edge count is bounded using its own hull. -/
theorem planar_hits (g : Regular S h) (hs : separated S) (b : Balanced ts w)
    (ha : A ⊆ S) (hn : 3 ≤ A.card) : hits A A (arcs ts) + 12 ≤ 6*A.card := by
  have ga := g.restrict ha
  obtain ⟨us,c⟩ := panels_exist ga (fun p hp q hq => hs p (ha hp) q (ha hq))
  let l := (arcs ts).filter (fun e => decide (e.1 ∈ A ∧ e.2 ∈ A))
  have hl : l.Nodup := (List.nodup_append.mp b.unique).1.filter _
  have sub : l ⊆ pool us := by
    rintro ⟨p,q⟩ he
    simp only [l,List.mem_filter,decide_eq_true_eq] at he
    have e := b.real _ (List.mem_append_left _ he.1)
    exact (c.pool_iff ga).mpr (e.restrict ha he.2.1 he.2.2)
  have ht := hl.length_le_of_subset sub
  rw [pool_length] at ht
  have := rim_three ga c hn
  have := c.euler ga (Finset.card_pos.mp (by omega))
  change l.length + 12 ≤ _
  omega

theorem Panel.once (a : Panel S h) (A : Finset ℂ) :
    hits A S a.arcs ≤ 1+hits A A a.arcs := by
  by_cases hp : a.p ∈ A <;> by_cases hq : a.q ∈ A <;> by_cases hr : a.r ∈ A <;>
    simp [hits,arcs,hp,hq,hr,a.cell.first,a.cell.second,a.cell.third]

theorem hit_once (ts : List (Panel S h)) (A : Finset ℂ) :
    hits A S (arcs ts) ≤ ts.length + hits A A (arcs ts) := by
  induction ts with
  | nil => simp [hits,arcs]
  | cons a l ih =>
    rw [arcs_cons,hits_append,hits_append,List.length_cons]
    have := a.once A
    omega

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Outside
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

open scoped Classical
variable {A : Finset ℂ} {ts : List (Panel S h)} {w : List Arc}

def exteriorArc (A : Finset ℂ) (e : Arc) : Bool := decide (e.1 ∉ A ∧ e.2 ∉ A)

theorem Balanced.complement (b : Balanced ts w) (ha : A ⊆ interior S w) :
    let l := (arcs ts).filter fun e => !exteriorArc A e
    l.Perm (l.map Prod.swap) := by
  let l := (arcs ts).filter fun e => !exteriorArc A e
  have hn : l.Nodup := (List.nodup_append.mp b.unique).1.filter _
  have no (e : Arc) (he : e ∈ w) : exteriorArc A e.swap=true := by
    simp only [exteriorArc,Prod.fst_swap,Prod.snd_swap,decide_eq_true_eq]
    exact ⟨fun h => (inside_iff.mp (ha h)).2 (b.ends.mem_iff.mpr (List.mem_map_of_mem he)),
      fun h => (inside_iff.mp (ha h)).2 (List.mem_map_of_mem he)⟩
  have flip (e : Arc) (he : e ∈ l) : e.swap ∈ l := by
    obtain ⟨h1,h2⟩ := List.mem_filter.mp he
    have hf := b.flip e (List.mem_append_left _ h1)
    have h3 : (!exteriorArc A e.swap)=true := by
      simpa only [exteriorArc,Prod.fst_swap,Prod.snd_swap,and_comm] using h2
    refine List.mem_filter.mpr ⟨(List.mem_append.mp hf).resolve_right ?_,h3⟩
    intro hh
    obtain ⟨x,hx,hxx⟩ := List.mem_map.mp hh
    rw [← hxx,no _ hx] at h3
    contradiction
  apply (List.perm_ext_iff_of_nodup hn (hn.map Prod.swap_injective)).mpr
  rintro ⟨p,q⟩
  rw [mem_flip]
  exact ⟨flip _,flip _⟩

theorem nonzero_polygon (l : List Arc)
    (hm : ∀ f : ℂ → ℕ, (l.map fun e => f e.1).sum = (l.map fun e => f e.2).sum)
    (hp : 0 < (l.map cross).sum) : 3 ≤ l.length := by
  cases l with
  | nil => simp at hp
  | cons e l =>
    obtain ⟨p,q⟩ := e
    cases l with
    | nil =>
      have hh := hm (fun z => if z=p then 1 else 0)
      by_cases eq : q=p
      · subst q; simp [cross,det,mul_comm] at hp
      simp [eq] at hh
    | cons f l =>
      obtain ⟨r,s⟩ := f
      cases l with
      | cons => simp
      | nil =>
        have h1 := hm (fun z => if z=p then 1 else 0)
        have h2 := hm (fun z => if z=r then 1 else 0)
        simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero] at h1 h2 hp
        have he : p=q ∧ r=s ∨ p=s ∧ r=q := by split_ifs at h1 h2 <;> grind
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [cross,det] at hp <;> linarith

theorem surface_pos (ht : 0 < ts.length) : 0 < surface ts := by
  induction ts with
  | nil => contradiction
  | cons a l ih =>
    have h0 : 0 ≤ surface l := by
      rcases Nat.eq_zero_or_pos l.length with he|he
      · rw [List.length_eq_zero_iff.mp he]; simp [surface]
      exact (ih he).le
    change 0 < a.t.face.area + surface l
    rw [a.t.area]
    linarith [a.t.pos]

/-- There are at least three directed triangle edges with both ends outside
any set of interior vertices. Pair the complementary arcs. The selected
ones carry all the signed area, so cannot form an empty walk or a digon. -/
theorem outside_three (b : Balanced ts w) (ha : A ⊆ interior S w) (ht : 0 < ts.length) :
    3 ≤ ((arcs ts).filter (exteriorArc A)).length := by
  let l := (arcs ts).filter fun e => !exteriorArc A e
  have hf : l.Perm (l.map Prod.swap) := b.complement ha
  have perm := List.filter_append_perm (exteriorArc A) (arcs ts)
  apply nonzero_polygon
  · intro f
    have hh := arc_ends ts f
    rw [← (perm.map _).sum_eq,← (perm.map (fun e => f e.2)).sum_eq] at hh
    simp only [List.map_append,List.sum_append] at hh
    have hc := (hf.map (fun e => f e.1)).sum_eq
    simp only [List.map_map,Function.comp_def,Prod.fst_swap,l] at hc
    rw [hc] at hh
    exact Nat.add_right_cancel hh
  have hh := (perm.map cross).sum_eq
  rw [List.map_append,List.sum_append,internal_area] at hh
  have hc := (hf.map cross).sum_eq
  rw [flip_cross] at hc
  unfold l at hc
  linarith [surface_pos ht]

theorem Panel.exact (a : Panel S h) (A : Finset ℂ) :
    2*hits A S a.arcs + (a.arcs.filter (exteriorArc A)).length =
      3+hits A A a.arcs := by
  by_cases hp : a.p ∈ A <;> by_cases hq : a.q ∈ A <;> by_cases hr : a.r ∈ A <;>
    simp [hits,arcs,exteriorArc,hp,hq,hr,a.cell.first,a.cell.second,a.cell.third]

theorem exact_hits (ts : List (Panel S h)) (A : Finset ℂ) :
    2*hits A S (arcs ts) + ((arcs ts).filter (exteriorArc A)).length =
      3*ts.length + hits A A (arcs ts) := by
  induction ts with
  | nil => simp [hits,arcs]
  | cons a l ih =>
    rw [arcs_cons,hits_append,hits_append,List.length_cons,List.filter_append,List.length_append]
    have := a.exact A
    omega

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Ten
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

theorem steps_to_ten {n : ℕ} (hl : 8 ≤ n) (hu : n ≤ 10) :
    bestSteps n ≤ 8 ∧ (n=8 → bestSteps n ≤ 7) := by
  have low := (threshold_bounds (show 2 ≤ n by omega)).1
  have lt : threshold n ≤ 8 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show 11 ≤ threshold n+2 by omega) 2
    omega
  have lt' : n=8 → threshold n ≤ 7 := by
    intro hn
    by_contra! h
    have h' := Nat.pow_le_pow_left (show 10 ≤ threshold n+2 by omega) 2
    omega
  have h0 : (threshold n + 3)^2 + 3 < 12*n+18 := by
    rcases hl.eq_or_lt with he|he
    · have h' := Nat.pow_le_pow_left (show threshold n+3 ≤ 10 by have := lt' he.symm; omega) 2
      omega
    have h' := Nat.pow_le_pow_left (show threshold n+3 ≤ 11 by omega) 2
    omega
  have h1 : ¬Exceptional n (threshold n) := by
    rintro ⟨j,m,he⟩
    have hh : 9 ≤ 9^(j+1) := by
      rw [pow_succ]
      have : 0 < (9:ℕ)^j := by positivity
      omega
    have he' := Nat.mul_le_mul hh (show 2 ≤ 3*m+2 by omega)
    omega
  rw [bestSteps,ite_eq_right h1]
  exact ⟨lt,lt'⟩

theorem ten_count {n b m t d e k : ℕ} (hl : 8 ≤ n) (hu : n ≤ 10)
    (hs : n ≤ m+b) (he : t+b+2=2*n) (hp : e+m ≤ m*m)
    (hg : 3 ≤ m → e+12 ≤ 6*m) (hf : 0<t → 2*d+3 ≤ 3*t+e)
    (ho : d ≤ t+e) (hk : k ≤ 8) (hx : n=8 → k ≤ 7)
    (hc : b+12*m ≤ k+2*d) : k ≤ b := by
  by_contra! h
  have ht : 0<t := by omega
  specialize hf ht
  rcases lt_or_ge m 3 with hm|hm
  · rcases show m=0 ∨ m=1 ∨ m=2 by omega with rfl|rfl|rfl <;> omega
  specialize hg hm
  omega

/-- The coordinate inequality through ten sites. There is no geometric
input beyond the sites, separation and the two cardinality bounds. -/
theorem through_ten (hs : separated S) (hn : 2 ≤ S.card) (hu : S.card ≤ 10) :
    candidate S.card (bestSteps S.card) + π ≤ objective S ∧
    (objective S = candidate S.card (bestSteps S.card) + π ↔ UnitMesh S (bestSteps S.card)) := by
  rcases lt_or_ge S.card 8 with hl|hl
  · exact through_seven hs hn (by omega)
  have hne := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨h,ts,cut,kept,out,g,c,r,_,he⟩ := construct hs hn (.refl _)
  rcases lt_or_ge (candidate S.card (bestSteps S.card) + π) (objective S) with hlt|hc
  · exact ⟨hlt.le,fun h => False.elim (hlt.ne' h),UnitMesh.value hne⟩
  let A := interior S out
  have ha : A ⊆ S := fun _ h => (inside_iff.mp h).1
  have hp := hits_max r.balance (Finset.Subset.refl A)
  have hg := planar_hits g hs r.balance ha
  have hf : 0 < kept.length → 2*hits A S (arcs kept)+3 ≤
      3*kept.length+hits A A (arcs kept) := by
    intro ht
    rw [← exact_hits]
    exact Nat.add_le_add_left (outside_three r.balance (Finset.Subset.refl A) ht) _
  have hcost := r.obstruction g c hs hn hc (Finset.Subset.refl A)
  have hm := (interior_size r.balance).1
  obtain ⟨hk,hk'⟩ := steps_to_ten hl hu
  have le := ten_count hl hu hm he hp hg hf (hit_once kept A) hk hk' hcost
  obtain ⟨a,b⟩ := r.lower g c hs hne (.refl _) le
  exact ⟨a,fun h => ⟨_,ts,g,c,(b h.le).2⟩,UnitMesh.value hne⟩

end GroemerDisks.Plane.Net
end

-- GroemerDisks.ShortBoundary
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {ts cut kept : List (Panel S h)} {w out : List Arc}

theorem sorted_rim (hn : 2 ≤ S.card) : ∃ w : List Arc, w.Perm (rim S) ∧ Sorted (w.map vec) := by
  obtain ⟨h,g⟩ := regular_exists S
  let le := fun a b : Arc => decide ((vec a).arg ≤ (vec b).arg)
  have hp := List.mergeSort_perm (rim S) le
  refine ⟨_,hp,?_,?_⟩
  · intro he
    have hl := congrArg List.length he
    rw [List.length_map,hp.length_eq,List.length_nil] at hl
    have := rim_length g hn
    omega
  rw [List.pairwise_map,List.pairwise_map]
  have aux := List.pairwise_mergeSort (le:=le)
    (by simp only [le,decide_eq_true_eq]; exact fun _ _ _ x y => x.trans y)
    (by intro a b; simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _)
    (rim S)
  simpa only [le,decide_eq_true_eq] using aux

/-- At most one step below the usual threshold, rounding alone handles
the exceptional obstruction. This lemma still needs a gluing of the
remaining faces, but no information about inner layers. -/
theorem Reduced.close (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : 2 ≤ S.card) (hw : w.Perm (rim S)) (sw : Sorted (w.map vec))
    (r : Reduced ts w cut kept out) (glue : Assembly (kept.map Panel.t) (out.map vec))
    (hnear : threshold S.card ≤ out.length + 1)
    (hc : objective S ≤ candidate S.card (threshold S.card+1) + π) :
    bestSteps S.card ≤ out.length := by
  obtain ⟨a,l,hf,hcut⟩ := r.changes.lifted sw.lifted
  rw [List.append_nil] at hcut
  have hp := rehead glue.toPaved (edge_all _) hf
  let fs := (kept.map Panel.t).map Tri.tile
  have he : faces fs = tris kept := by simp [fs,tris,faces,Function.comp_def,Tri.tile]
  have hl : (a::l).length=out.length := by rw [← hf.length_eq,List.length_map]
  have hn' := Finset.card_pos.mp (show 0<S.card by omega)
  have hE := r.euler g c hn' hw
  have hw' := r.balance.length hs
  have hcut' : Cuts ((tris cut).reverse) (exterior a l) := by
    simpa only [tris,List.map_reverse,List.map_map,Function.comp_def] using hcut
  have ht := hcut'.account
  simp only [areaSum,stretchSum,List.map_reverse,List.sum_reverse] at ht
  change 2*(2-√3)*debt (exterior a l) ≤ areaSum (tris cut) - stretchSum (tris cut) ∧
    (areaSum (tris cut) - stretchSum (tris cut) ≤ 2*(2-√3)*debt (exterior a l) →
      (tris cut).reverse=[]) at ht
  rw [← surface_eq] at ht
  have hg := grouped_area (r.paired g)
  have hEuler : ((tris kept).length:ℝ)+out.length+2=2*(S.card:ℝ) := by
    rw [tris,List.length_map]
    exact_mod_cast hE
  have hr : candidate S.card out.length =
      (tris kept).length*√3 + 2*(out.length:ℝ) := by
    unfold candidate alpha
    linarith [congrArg (fun x => x*√3) hEuler]
  have hhi : candidate S.card (threshold S.card + 1) ≤
      candidate S.card out.length + 2*alpha := by
    have hv : (threshold S.card:ℝ) ≤ out.length+1 := by exact_mod_cast hnear
    simp only [candidate,Nat.cast_add,Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left hv alpha_pos.le]
  rw [r.identity g c hw] at hc
  rw [hr] at hhi
  have bound : scale*errSum (tris kept) + debt (exterior a l) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*alpha from mul_pos (by norm_num) alpha_pos)
    rw [mul_add,← mul_assoc,alpha,rate]
    unfold alpha at hhi
    linarith [ht.1]
  have formrep : ∃ x y z : ℤ, ((a::l).length:ℤ)^2-6*fs.length=form x y z := by
    rcases bound.eq_or_lt with h|h
    · have tight : β*errSum (tris kept) + 2*(2-√3)*debt (exterior a l)=2*alpha := by
        have hh := congrArg (fun x => 2*alpha*x) h
        rw [mul_add,← mul_assoc,alpha,rate,mul_one] at hh
        exact hh
      have ha := ht.2 (by linarith [ht.1])
      rw [ha] at hcut'
      have hd := hcut'.account.1
      simp only [areaSum,stretchSum,List.map_nil,List.sum_nil,sub_zero] at hd
      have hz : debt (exterior a l) ≤ 0 :=
        nonpos_of_mul_nonpos_right hd (show 0 < 2*alpha from mul_pos (by norm_num) alpha_pos)
      have eq := face_slack (r.paired g) (by linarith [ht.1])
      apply round_limit hp
      · rw [he]
        linarith [debt_nonneg (exterior a l)]
      · exact hz
      · rw [lengths_agree hf,hl]
        linarith [ht.1]
      intro u hu
      apply eq
      rw [← he]
      exact List.mem_map_of_mem hu
    apply round_small hp
    rw [he]; exact h
  simp only [hl,fs,List.length_map] at formrep
  obtain ⟨hcp,hx⟩ := repr_bound (n:=S.card) hE formrep
  have low := floor_bound (threshold_bounds hn).1 hcp
  rw [bestSteps]
  split
  · by_contra! hn
    rw [show out.length=threshold S.card by omega] at hx
    contradiction
  exact low

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Remaining
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {ts cut kept : List (Panel S h)} {w out : List Arc}

/-- What is still needed of the interior layers, as one inequality. -/
def Reach (kept : List (Panel S h)) (out : List Arc) : Prop :=
  (threshold S.card:ℝ) ≤ out.length + scale*errSum (tris kept)

theorem reach_of_peels (hn : 2 ≤ S.card) {r : ℕ}
    (hl : Peels S.card out.length r (tris kept)) : Reach kept out := by
  obtain ⟨layers,price⟩ := peel_bounds hl
  have he := floor_bound (threshold_bounds hn).1 (isoperimetric layers)
  have hc : (threshold S.card:ℝ) ≤ out.length+(r:ℝ) := by exact_mod_cast he
  have hp := mul_le_mul_of_nonneg_left price scale_pos.le
  unfold Reach
  linarith [congrArg (fun x => x*(r:ℝ)) scale_pi]

theorem Reduced.budget (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : 2 ≤ S.card) (hw : w.Perm (rim S)) (r : Reduced ts w cut kept out)
    {k : ℕ} (hc : objective S ≤ candidate S.card k + π) :
    (out.length:ℝ)+2*(scale*errSum (tris kept)) ≤ k := by
  have hh := r.estimate g c hs (Finset.card_pos.mp (by omega)) hw
  have ht := (removal_price cut r.angles).1
  apply le_of_mul_le_mul_left _ alpha_pos
  rw [← rate] at hh
  unfold candidate at hh hc
  unfold alpha at hh hc ⊢
  linarith

/-- The gluing condition is confined to two counts at exceptional sizes. -/
def GlueIfNeeded (kept : List (Panel S h)) (out : List Arc) : Prop :=
  Exceptional S.card (threshold S.card) →
  threshold S.card ≤ out.length+1 → out.length ≤ threshold S.card →
  Assembly (kept.map Panel.t) (out.map vec)

def Claim (S : Finset ℂ) : Prop :=
  candidate S.card (bestSteps S.card)+π ≤ objective S ∧
  (objective S=candidate S.card (bestSteps S.card)+π ↔ UnitMesh S (bestSteps S.card))

theorem Reduced.finish (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : 2 ≤ S.card) (hw : w.Perm (rim S)) (sw : Sorted (w.map vec))
    (r : Reduced ts w cut kept out)
    (reach : out.length < threshold S.card → Reach kept out)
    (glue : GlueIfNeeded kept out) : Claim S := by
  have nonempty := Finset.card_pos.mp (show 0<S.card by omega)
  rcases lt_or_ge (candidate S.card (bestSteps S.card) + π) (objective S) with hlt|hc
  · exact ⟨hlt.le,fun h => False.elim (hlt.ne' h),UnitMesh.value nonempty⟩
  have budget := r.budget g c hs hn hw hc
  have bound : bestSteps S.card ≤ out.length := by
    by_contra! low
    by_cases ex : Exceptional S.card (threshold S.card)
    · have hbest : bestSteps S.card=threshold S.card+1 := by rw [bestSteps,ite_eq_left ex]
      rw [hbest] at budget hc low
      push_cast at budget
      have hnear : threshold S.card ≤ out.length+1 := by
        rcases lt_or_ge out.length (threshold S.card) with h|h
        · have step := reach h
          unfold Reach at step
          have le : (threshold S.card:ℝ) ≤ out.length+1 := by linarith
          exact_mod_cast le
        omega
      have hclose := r.close g c hs hn hw sw (glue ex hnear (by omega)) hnear hc
      omega
    rw [bestSteps,ite_eq_right ex] at budget low
    have step := reach low
    unfold Reach at step
    have le : (threshold S.card:ℝ) ≤ out.length := by linarith
    exact low.not_ge (by exact_mod_cast le)
  obtain ⟨a,b⟩ := r.lower g c hs nonempty hw bound
  exact ⟨a,fun h => ⟨_,ts,g,c,(b h.le).2⟩,UnitMesh.value nonempty⟩

/-- The two outstanding conditions only concern the result of a
construction that Lean already proves exists for every allowed input. -/
theorem reduce_all (hs : separated S) (hn : 2 ≤ S.card) :
    ∃ (h : Height) (ts cut kept : List (Panel S h)) (w out : List Arc),
      Regular S h ∧ Complete ts ∧ w.Perm (rim S) ∧ Sorted (w.map vec) ∧
      Reduced ts w cut kept out ∧ LocalTest (kept.map Panel.t) ∧
      kept.length+out.length+2=2*S.card ∧
      ((out.length < threshold S.card → Reach kept out) → GlueIfNeeded kept out → Claim S) := by
  obtain ⟨w,hw,sw⟩ := sorted_rim hn
  obtain ⟨h,ts,cut,kept,out,g,c,r,lt,he⟩ := construct hs hn hw
  exact ⟨h,ts,cut,kept,w,out,g,c,hw,sw,r,lt,he,r.finish g c hs hn hw sw⟩

/-- At 121 sites, a hypothetical strict improvement with a glued boundary
must have at most 34 edges even after all the trims. -/
theorem first_short (hs : separated S) (hn : S.card=121)
    (g : Regular S h) (c : Complete ts) (hw : w.Perm (rim S)) (sw : Sorted (w.map vec))
    (r : Reduced ts w cut kept out)
    (glue : Assembly (kept.map Panel.t) (out.map vec))
    (hc : objective S < 74+203*√3+π) : out.length ≤ 34 := by
  by_contra! bad
  have hx : threshold S.card = 36 := by
    rw [hn]
    have ha : 38 ≤ Nat.sqrt (12*121-4) := Nat.le_sqrt'.mpr (by decide)
    have hb : Nat.sqrt (12*121-4) < 39 := Nat.sqrt_lt'.mpr (by decide)
    unfold threshold
    omega
  have ex : Exceptional S.card (threshold S.card) := ⟨0,2,by rw [hx,hn]; decide⟩
  have ht := r.close g c hs (by omega) hw sw glue (by omega) (by
    rw [hx,hn,show 36+1=37 by rfl,first_value]
    exact hc.le)
  rw [bestSteps,ite_eq_left ex,hx] at ht
  have hh := (r.lower g c hs (Finset.card_pos.mp (by omega)) hw ht).1
  rw [hn,show 36+1=37 by rfl,first_value] at hh
  exact hc.not_ge hh

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Patch
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Mono (d : List Arc) (f : ℂ → ℂ) := ∀ e ∈ d, f e.1 = f e.2

/-- The last field counts components by allowing any coloring constant
on edges. Isolated vertices get a vote too. -/
structure Patch (U : Finset ℂ) (ts : List (Panel S h)) (w : List Arc) : Prop where
  bal : Balanced ts w
  sub : U ⊆ S
  sites : ∀ e ∈ graph ts w, e.1 ∈ U
  chi : ∀ f, Mono (graph ts w) f →
    2*(U.image f).card + ts.length + w.length ≤ 2*U.card

theorem Patch.both (a : Patch U ts w) (e : Arc) (he : e ∈ graph ts w) :
    e.1 ∈ U ∧ e.2 ∈ U := ⟨a.sites e he,a.sites e.swap (a.bal.flip _ he)⟩

theorem complete_mono (g : Regular S h) (c : Complete ts)
    (f : ℂ → ℂ) (hf : Mono (pool ts) f) (hn : S.Nonempty) :
    (S.image f).card ≤ 1 := by
  obtain ⟨d,hd⟩ := direction S
  obtain ⟨m,hm,hmax⟩ := S.exists_max_image (dot d) hn
  have aux : ∀ x ∈ S, f x=f m := by
    by_contra! bad
    obtain ⟨x,hx,he⟩ := bad
    obtain ⟨p,hp,top⟩ := (S.filter fun y => f y ≠ f m).exists_max_image
      (dot d) ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    obtain ⟨hp,hne⟩ := mem_filter.mp hp
    have lt := lt_of_le_of_ne (hmax p hp) (hd _ hp _ hm (fun h => hne (congrArg f h)))
    obtain ⟨q,e,hq⟩ := g.ascend hp d ⟨m,hm,by rw [diff_dot]; exact sub_pos.mpr lt⟩
    have eq : f p=f q := hf _ ((c.pool_iff g).mpr e)
    rw [diff_dot] at hq
    exact (sub_pos.mp hq).not_ge (top q (mem_filter.mpr ⟨e.right,eq ▸ hne⟩))
  exact card_le_one.mpr (by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (aux x hx).trans (aux y hy).symm)

theorem Complete.patch (g : Regular S h) (c : Complete ts) (hn : S.Nonempty) :
    Patch S ts (rim S) := by
  refine ⟨c.balanced g,Subset.rfl,fun e he => ((c.balanced g).real _ he).left,?_⟩
  intro f hf
  have := complete_mono g c f hf hn
  have := c.euler g hn
  omega

theorem Patch.move (a : Patch U ts w) (pt : ts.Perm us) (pw : w.Perm v) :
    Patch U us v := by
  have hp : (graph ts w).Perm (graph us v) :=
    (pt.flatMap_right Panel.arcs).append (pw.map Prod.swap)
  refine ⟨a.bal.move pt pw,a.sub,fun e he => a.sites _ (hp.mem_iff.mpr he),?_⟩
  intro f hf
  rw [← pt.length_eq,← pw.length_eq]
  exact a.chi _ (fun e he => hf _ (hp.mem_iff.mp he))

theorem Patch.drop (a : Panel S h) (b : Patch U (a::ts) ((a.p,a.q)::w)) :
    Patch U ts (splitAt a w) := by
  have hp := remove_perm a ts w
  refine ⟨b.bal.drop a,b.sub,fun e he => b.sites _ (hp.mem_iff.mpr (by simp [he])),?_⟩
  intro f hf
  have hx : f a.r=f a.p := hf (a.r,a.p) (List.mem_append_right _ (by simp [splitAt]))
  have hy : f a.q=f a.r := hf (a.q,a.r) (List.mem_append_right _ (by simp [splitAt]))
  have hc := b.chi f (by
    intro e he
    have hh := hp.mem_iff.mp he
    simp only [List.mem_cons] at hh
    rcases hh with rfl|rfl|hh
    · exact (hy.trans hx).symm
    · exact hy.trans hx
    exact hf _ hh)
  simp only [splitAt,List.length_cons] at hc ⊢
  omega

theorem Patch.budget (b : Patch U ts w) (hn : U.Nonempty) :
    ∃ k, 2*k+2+ts.length+w.length ≤ 2*U.card ∧
    ∀ f, Mono (graph ts w) f → (U.image f).card ≤ k+1 := by
  let k := (2*U.card-ts.length-w.length-2)/2
  have h0 := b.chi (fun _ => 0) (fun _ _ => rfl)
  have hp := card_pos.mpr (hn.image (fun _ => (0:ℂ)))
  refine ⟨k,?_,?_⟩
  · unfold k; omega
  intro f hf
  have := b.chi f hf
  unfold k
  omega

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Colors
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def darts (ts : List (Panel S h)) (w : List Arc) := (graph ts w).toFinset
@[simp] theorem mem_darts {e : Arc} : e ∈ darts ts w ↔ e ∈ graph ts w := List.mem_toFinset

theorem Balanced.darts_card (b : Balanced ts w) :
    (darts ts w).card=3*ts.length+w.length := by
  rw [darts,List.toFinset_card_of_nodup b.unique,graph,List.length_append,arc_length,List.length_map]

theorem Balanced.even (b : Balanced ts w) : ∃ k, 3*ts.length+w.length=2*k := by
  obtain ⟨d,u⟩ := direction S
  let X := darts ts w
  let f := fun e : Arc => dot d e.1 < dot d e.2
  have hn : ∀ e ∈ X, ¬f e ↔ f e.swap := by
    intro e he
    have hh := b.real e (mem_darts.mp he)
    have heq := u _ hh.left _ hh.right hh.ne
    unfold f
    simp only [Prod.fst_swap,Prod.snd_swap]
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) heq.symm,fun h => h.not_gt⟩
  have he : X.filter (fun e => ¬f e) = (X.filter f).image Prod.swap := by
    ext e
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨he,h⟩
      exact ⟨e.swap,mem_filter.mpr ⟨mem_darts.mpr (b.flip _ (mem_darts.mp he)),
        (hn e he).mp h⟩,Prod.swap_swap _⟩
    rintro ⟨z,hz,rfl⟩
    obtain ⟨hz,hf⟩ := mem_filter.mp hz
    have hm := mem_darts.mpr (b.flip _ (mem_darts.mp hz))
    exact ⟨hm,(hn _ hm).mpr (by simpa only [Prod.swap_swap] using hf)⟩
  refine ⟨(X.filter f).card,?_⟩
  have h1 := card_filter_add_card_filter_not (s:=X) f
  rw [he,card_image_of_injective _ Prod.swap_injective] at h1
  rw [← b.darts_card,two_mul]
  exact h1.symm

def Price (U : Finset ℂ) (ts : List (Panel S h)) (w : List Arc) (b : ℕ) :=
  2*b+3*ts.length+w.length+6 = 6*U.card

theorem Patch.price (a : Patch U ts w) (hn : U.Nonempty) :
    ∃ b, Price U ts w b := by
  obtain ⟨k,hk,_⟩ := a.budget hn
  obtain ⟨e,he⟩ := a.bal.even
  exact ⟨3*U.card-e-3,by unfold Price; omega⟩

def breaks (ts : List (Panel S h)) (w : List Arc) (f : ℂ → ℂ) :=
  (darts ts w).filter fun e => f e.1 ≠ f e.2

/-- Identifying two different colors loses at most one color and eliminates
at least the two orientations of one disagreeing edge. -/
theorem Patch.colors (a : Patch U ts w) (f : ℂ → ℂ) :
    2*(U.image f).card + ts.length + w.length ≤
      2*U.card + (breaks ts w f).card := by
  by_cases h : Mono (graph ts w) f
  · exact (a.chi f h).trans (Nat.le_add_right _ _)
  unfold Mono at h
  push Not at h
  obtain ⟨e,he,hn⟩ := h
  let u := fun x => if x=f e.1 then f e.2 else x
  let g := u ∘ f
  have card : (U.image f).card ≤ (U.image g).card + 1 := by
    have sub : U.image f ⊆ insert (f e.1) (U.image g) := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      by_cases hp' : f p=f e.1
      · exact mem_insert.mpr (.inl hp')
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨_,hp,by simp [g,u,hp']⟩))
    exact (card_le_card sub).trans (card_insert_le ..)
  have h1 : e ∈ breaks ts w f := mem_filter.mpr ⟨mem_darts.mpr he,hn⟩
  have h2 : e.swap ∈ (breaks ts w f).erase e := by
    refine mem_erase.mpr ⟨?_,mem_filter.mpr ⟨mem_darts.mpr (a.bal.flip e he),hn.symm⟩⟩
    exact fun hh => (a.bal.real e he).ne.symm (congrArg Prod.fst hh)
  have eq : g e.1=g e.2 := by simp [g,u,hn.symm]
  have sub : breaks ts w g ⊆ ((breaks ts w f).erase e).erase e.swap := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨hz,?_⟩⟩⟩
    · rintro rfl; exact hz' eq.symm
    · rintro rfl; exact hz' eq
    intro hh
    exact hz' (congrArg u hh)
  have loss : (breaks ts w g).card+2 ≤ (breaks ts w f).card := by
    have := card_le_card sub
    have := card_erase_add_one h1
    have := card_erase_add_one h2
    omega
  have := a.colors g
  omega
termination_by (breaks ts w f).card
decreasing_by exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) loss

end GroemerDisks.Plane.Net
end

-- GroemerDisks.RestrictPatch
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Within (I : Finset ℂ) (e : Arc) : Prop := e.1 ∈ I ∧ e.2 ∈ I
def innerWord (I : Finset ℂ) (l : List Arc) := l.filter fun e => decide (Within I e)

@[simp] theorem mem_inner {e : Arc} : e ∈ innerWord I w ↔ e ∈ w ∧ Within I e := by
  simp [innerWord]
theorem flip_within (e : Arc) : Within I e.swap ↔ Within I e := by simp [Within,and_comm]

def Inside (I : Finset ℂ) (ts : List (Panel S h)) :=
  ∀ e ∈ arcs ts, Within I e

theorem graph_inner (hi : Inside I ts) (w : List Arc) :
    graph ts (innerWord I w) = innerWord I (graph ts w) := by
  have h1 : innerWord I (arcs ts) = arcs ts :=
    List.filter_eq_self.mpr (fun e he => decide_eq_true (hi e he))
  have h2 : (innerWord I w).map Prod.swap = innerWord I (w.map Prod.swap) := by
    induction w with
    | nil => rfl
    | cons e l ih =>
      by_cases he : Within I e
      · simp [innerWord,flip_within,he] at ih ⊢; exact ih
      simp [innerWord,flip_within,he] at ih ⊢; exact ih
  rw [graph,graph,h2]
  unfold innerWord at *
  rw [List.filter_append,h1]

theorem extend_colors (f : ℂ → ℂ) (hi : I ⊆ U) :
    ∃ g : ℂ → ℂ, (∀ x ∈ I, g x=f x) ∧
      (U.image g).card + I.card = (I.image f).card + U.card := by
  classical
  suffices h : ∀ A : Finset ℂ, Disjoint I A → ∃ g : ℂ → ℂ, (∀ x ∈ I, g x=f x) ∧
      ((I ∪ A).image g).card = (I.image f).card + A.card by
    obtain ⟨g,hg,hc⟩ := h (U \ I) (disjoint_sdiff_self_right)
    rw [union_sdiff_of_subset hi] at hc
    exact ⟨g,hg,by have := card_sdiff_add_card_eq_card hi; omega⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨f,fun _ _ => rfl,by simp⟩
  | @insert x A hx ih =>
    intro hd
    rw [disjoint_insert_right] at hd
    obtain ⟨g,hg,hc⟩ := ih hd.2
    obtain ⟨z,hz⟩ := ((I ∪ A).image g).exists_notMem
    let g' := fun y => if y=x then z else g y
    have he (y) (hy : y ∈ I ∪ A) : g' y=g y := by
      have hne : y ≠ x := by rintro rfl; simp [hd.1,hx] at hy
      simp [g',hne]
    refine ⟨g',fun y hy => (he y (mem_union_left _ hy)).trans (hg _ hy),?_⟩
    rw [union_insert,image_insert,show g' x=z by simp [g'],image_congr he,
      card_insert_of_notMem hz,card_insert_of_notMem hx,hc,add_assoc]

/-- Once all triangles touching discarded sites are gone, restrict to
the internal graph. The discarded edges pay for all extra colors. -/
theorem Patch.restrict (a : Patch U ts w) (hi : I ⊆ U) (ht : Inside I ts) :
    Patch I ts (innerWord I w) := by
  have eq := graph_inner ht w
  have bn : Balanced ts (innerWord I w) := by
    constructor
    · rw [eq]; exact a.bal.unique.filter _
    · rw [eq]
      intro e he
      obtain ⟨he,hh⟩ := mem_inner.mp he
      exact mem_inner.mpr ⟨a.bal.flip _ he,(flip_within _).mpr hh⟩
    rw [eq]
    exact fun e he => a.bal.real _ (mem_inner.mp he).1
  refine ⟨bn,hi.trans a.sub,?_,?_⟩
  · rw [eq]; exact fun e he => (mem_inner.mp he).2.1
  intro f hf
  obtain ⟨g,hg,hc⟩ := extend_colors f hi
  have dis : Disjoint (breaks ts w g) (darts ts (innerWord I w)) := by
    apply disjoint_left.mpr
    intro e he hd
    have hid := mem_darts.mp hd
    have hm := hf e hid
    rw [eq] at hid
    obtain ⟨_,hp,hq⟩ := mem_inner.mp hid
    exact (mem_filter.mp he).2 (by rw [hg _ hp,hg _ hq,hm])
  have sub : breaks ts w g ∪ darts ts (innerWord I w) ⊆ darts ts w := by
    intro e he
    rcases mem_union.mp he with h|h
    · exact (mem_filter.mp h).1
    rw [mem_darts,eq,mem_inner] at h
    exact mem_darts.mpr h.1
  have hh := card_le_card sub
  rw [card_union_of_disjoint dis,bn.darts_card,a.bal.darts_card] at hh
  have := a.colors g
  omega

end GroemerDisks.Plane.Net
end

-- GroemerDisks.FanGap
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

/-- A ray from a site supports at most one regular edge. -/
theorem opposite_line {x : ℂ} (g : Regular S h) (e : Link S h p q) (f : Link S h p x)
    (hne : x ≠ q) (hz : orient p q x=0) : dot (q-p) (x-p) ≤ 0 := by
  by_contra! hp
  have hh : 0 < dot (x-p) (q-p) := by unfold dot at hp ⊢; linarith
  have hz' : orient p x q=0 := by unfold orient det at hz ⊢; linarith
  have ha := (e.short g x f.right hz).resolve_left hp.not_ge
  have hb := (f.short g q e.right hz').resolve_left hh.not_ge
  have hd := len_pos hne
  simp only [dot,Complex.sub_re,Complex.sub_im] at ha hb hd
  linarith

def level (p q x : ℂ) : ℕ :=
  if 0 < orient p q x then 0 else if orient p q x=0 then 1 else 2

def slope (p q x : ℂ) := -dot (q-p) (x-p) / orient p q x

theorem sector_order {x y : ℂ} (g : Regular S h) (e : Link S h p q)
    (f : Cell S h p x y) (hx : x ≠ q) (hy : y ≠ q) :
    level p q x < level p q y ∨
      (level p q x = level p q y ∧ slope p q x < slope p q y) := by
  have h0 : 0 < dot (q-p) (x-p)*orient p q y - dot (q-p) (y-p)*orient p q x := by
    convert mul_pos (len_pos e.ne) f.pos using 1
    simp only [dot,orient,det]; ring
  have hn : orient p q x < 0 → 0 < orient p q y → False := by
    intro h k
    apply f.no_skip g e _ k
    unfold orient det at h ⊢; linarith
  have h1 (h : orient p q x=0) : orient p q y < 0 := by
    rw [h,mul_zero,sub_zero] at h0
    exact neg_of_mul_pos_right h0 (opposite_line g e f.edge hx h)
  have h2 (h : orient p q y=0) : 0 < orient p q x := by
    rw [h,mul_zero,zero_sub,neg_pos] at h0
    exact pos_of_mul_neg_right h0 (opposite_line g e f.cycle.cycle.edge.symm hy h)
  rcases lt_trichotomy 0 (orient p q x) with a|a|a
  · by_cases b : 0 < orient p q y
    · right
      simp only [level,a,b,ite_true,true_and,slope,div_lt_div_iff₀ a b]
      linarith
    left; unfold level; split_ifs <;> omega
  · have b := h1 a.symm
    left
    simp [level,a.symm,b.not_gt,b.ne]
  have b : orient p q y < 0 := lt_of_le_of_ne (le_of_not_gt (hn a))
    (fun h => a.not_gt (h2 h))
  right
  simp only [level,not_lt.mpr a.le,not_lt.mpr b.le,a.ne,b.ne,ite_false,true_and,slope]
  rw [← neg_div_neg_eq,← neg_div_neg_eq (a:=-dot (q-p) (y-p)),
    div_lt_div_iff₀ (neg_pos.mpr a) (neg_pos.mpr b)]
  linarith

theorem arc_side {x y : ℂ} (g : Regular S h) (f : Cell S h p x y)
    (hx : (p,x) ∈ arcs ts) : (y,p) ∈ arcs ts := (arc_next g f hx).2

/-- If the triangles at p miss even one possible link, a nonempty fan
has a first ray with no preceding triangle. -/
theorem fan_gap (g : Regular S h) (e : Link S h p q)
    (he : (p,q) ∉ arcs ts) (ht : ∃ x, (p,x) ∈ arcs ts) :
    ∃ y, (y,p) ∈ arcs ts ∧ (p,y) ∉ arcs ts := by
  let X := S.filter fun x => (p,x) ∈ arcs ts
  have mem {x : ℂ} : x ∈ X ↔ (p,x) ∈ arcs ts := by
    refine ⟨fun hh => (mem_filter.mp hh).2,?_⟩
    intro h
    obtain ⟨_,f,_⟩ := arc_info h
    exact mem_filter.mpr ⟨f.second,h⟩
  obtain ⟨x,hx⟩ := ht
  obtain ⟨z,hz,hm⟩ := X.exists_max_image (level p q) ⟨x,mem.mpr hx⟩
  let Y := X.filter fun y => level p q y=level p q z
  obtain ⟨a,ha,hs⟩ := Y.exists_max_image (slope p q) ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨ha,hz'⟩ := mem_filter.mp ha
  obtain ⟨y,f,_,hr⟩ := arc_info (mem.mp ha)
  refine ⟨y,hr,?_⟩
  intro hy
  have na : a ≠ q := fun eq => he (eq ▸ mem.mp ha)
  have ny : y ≠ q := fun eq => he (eq ▸ hy)
  rcases sector_order g e f na ny with l|⟨le,lt⟩
  · exact l.not_ge (hz'.symm ▸ hm y (mem.mpr hy))
  exact lt.not_ge (hs y (mem_filter.mpr ⟨mem.mpr hy,le.symm.trans hz'⟩))

end GroemerDisks.Plane.Net
end

-- GroemerDisks.OpenFace
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

structure Opening (a : Panel S h) (p q r : ℂ) : Prop where
  cell : Cell S h p q r
  order : a.arcs.Perm [(p,q),(q,r),(r,p)]
  word : Assembly [a.t] [q-p,r-q,p-r]

variable {a : Panel S h}

theorem Opening.cycle (o : Opening a p q r) : Opening a q r p :=
  ⟨o.cell.cycle,o.order.trans (List.perm_append_comm (l₁:=[(p,q)]) (l₂:=[(q,r),(r,p)])),
    Assembly.cycle (a:=[q-p]) (b:=[r-q,p-r]) o.word⟩

theorem Panel.opening (a : Panel S h) : Opening a a.p a.q a.r := by
  refine ⟨a.cell,.refl _,?_⟩
  have hc := Assembly.cell a.t
  rw [Tri.boundary,a.ueq,a.veq,a.weq] at hc
  exact hc

theorem open_at (he : (p,q) ∈ arcs ts) : ∃ a ∈ ts, ∃ r, Opening a p q r := by
  obtain ⟨a,ha,hh⟩ := List.mem_flatMap.mp he
  refine ⟨a,ha,?_⟩
  simp only [Panel.arcs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hh
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,a.opening⟩
  · exact ⟨_,a.opening.cycle⟩
  exact ⟨_,a.opening.cycle.cycle⟩

def detour (p q r : ℂ) (w : List Arc) := (p,r)::(r,q)::w

theorem Opening.graphPerm (o : Opening a p q r) (ts : List (Panel S h)) (l : List Arc) :
    (Net.graph (a::ts) ((p,q)::l)).Perm
      ((p,q)::(q,p)::Net.graph ts (detour p q r l)) := by
  let s := arcs ts
  let k := l.map Prod.swap
  let x := (q,r)
  let y := (r,p)
  have h1 : (s ++ y::x::k).Perm (y::x::(s++k)) :=
    List.perm_middle.trans (.cons _ List.perm_middle)
  have h2 : (x::y::(s++k)).Perm (s ++ y::x::k) :=
    (List.Perm.swap _ _ _).trans h1.symm
  have h3 : (x::y::(s ++ (q,p)::k)).Perm
      ((q,p)::x::y::(s++k)) :=
    List.perm_middle (l₁:=x::y::s)
  exact ((o.order.append_right (arcs ts)).append_right (((p,q)::l).map Prod.swap)).trans
    (.cons _ (h3.trans (.cons _ h2)))

theorem Opening.pop (o : Opening a p q r) (b : Patch U (a::ts) ((p,q)::w)) :
    Patch U ts (detour p q r w) := by
  have hp := o.graphPerm ts w
  have hn := hp.nodup_iff.mp b.bal.unique
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  have sub (e : Arc) (he : e ∈ graph ts (detour p q r w)) :
      e ∈ graph (a::ts) ((p,q)::w) := hp.mem_iff.mpr (by simp [he])
  refine ⟨⟨hn.2.2,?_,fun e he => b.bal.real e (sub e he)⟩,b.sub,
    fun e he => b.sites e (sub e he),?_⟩
  · rintro ⟨x,y⟩ he
    have hh := hp.mem_iff.mp (b.bal.flip _ (sub _ he))
    simp only [List.mem_cons,Prod.swap_prod_mk,Prod.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|hh
    · exact False.elim (hn.2.1 he)
    · exact False.elim (hn.1.2 he)
    exact hh
  intro f hf
  have hx : f r=f p := hf (r,p) (List.mem_append_right _ (by simp [detour]))
  have hy : f q=f r := hf (q,r) (List.mem_append_right _ (by simp [detour]))
  have hc := b.chi f (by
    intro e he
    have hh := hp.mem_iff.mp he
    simp only [List.mem_cons] at hh
    rcases hh with rfl|rfl|hh
    · exact (hy.trans hx).symm
    · exact hy.trans hx
    exact hf _ hh)
  simp only [detour,List.length_cons] at hc ⊢
  omega

theorem inner_count {a : Panel S h} (o : Opening a p q r) (hq : q ∉ I)
    (ts : List (Panel S h)) (w : List Arc) :
    (innerWord I (graph (a::ts) ((p,q)::w))).length =
    (innerWord I (graph ts (detour p q r w))).length := by
  have hh := ((o.graphPerm ts w).filter (fun e => decide (Within I e))).length_eq
  simpa [innerWord,Within,hq] using hh

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Strip
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Middle (U : Finset ℂ) (ts : List (Panel S h)) (w : List Arc) :=
  U.filter fun p => p ∉ w.map Prod.fst ∧ Occupied ts w p

theorem middle_iff : p ∈ Middle U ts w ↔ p ∈ U ∧ p ∉ w.map Prod.fst ∧ Occupied ts w p :=
  mem_filter

theorem middle_sub : Middle U ts w ⊆ U := filter_subset _ _

theorem Patch.interior (a : Patch U ts w) : Middle U ts w ⊆ Net.interior S w := by
  intro p hp
  obtain ⟨hu,hp,_⟩ := middle_iff.mp hp
  exact inside_iff.mpr ⟨a.sub hu,hp⟩

theorem Patch.gap (a : Patch U ts w) (hp : p ∈ w.map Prod.fst) :
    ∃ q, Link S h p q ∧ (p,q) ∉ arcs ts := by
  obtain ⟨⟨q,x⟩,he,rfl⟩ := List.mem_map.mp (a.bal.ends.mem_iff.mp hp)
  refine ⟨q,(a.bal.side he).symm,?_⟩
  intro hf
  exact (List.nodup_append.mp a.bal.unique).2.2 _ hf _
    (List.mem_map.mpr ⟨(q,x),he,rfl⟩) rfl

def Missing (I : Finset ℂ) (ts : List (Panel S h)) :=
  ∀ p, p ∉ I → (∃ x, (p,x) ∈ arcs ts) → ∃ q, Link S h p q ∧ (p,q) ∉ arcs ts

theorem Patch.missing (a : Patch U ts w) : Missing (Middle U ts w) ts := by
  rintro p hp ⟨q,hq⟩
  apply a.gap
  by_contra hn
  have he : (p,q) ∈ graph ts w := List.mem_append_left _ hq
  exact hp (middle_iff.mpr ⟨a.sites _ he,hn,q,he⟩)

theorem Patch.strip {ts : List (Panel S h)} {w : List Arc} (g : Regular S h) (a : Patch U ts w) (hi : I ⊆ U) (hm : Missing I ts) :
    ∃ (old kept : List (Panel S h)) (v : List Arc),
      ts.Perm (old++kept) ∧ Inside I kept ∧ Patch I kept v ∧
      (innerWord I (graph ts w)).length = 3*kept.length+v.length := by
  by_cases ht : Inside I ts
  · refine ⟨[],ts,_,.refl _,ht,a.restrict hi ht,?_⟩
    rw [← graph_inner ht,graph,List.length_append,arc_length,List.length_map]
  have hbad : ∃ p, p ∉ I ∧ ∃ x, (p,x) ∈ arcs ts := by
    by_contra! h
    apply ht
    rintro ⟨p,q⟩ he
    obtain ⟨r,_,hr,_⟩ := arc_info he
    exact ⟨by_contra fun hn => h p hn _ he,by_contra fun hn => h q hn _ hr⟩
  obtain ⟨p,hp,hout⟩ := hbad
  obtain ⟨q,eq,hq⟩ := hm p hp hout
  obtain ⟨y,hy,hno⟩ := fan_gap g eq hq hout
  obtain ⟨b,hb,r,op⟩ := open_at hy
  obtain ⟨x,z,ew⟩ := List.mem_iff_append.mp (a.bal.on_rim hy hno)
  obtain ⟨s,t,et⟩ := List.mem_iff_append.mp hb
  have pt : ts.Perm (b::(s++t)) := et ▸ List.perm_middle
  have pw : w.Perm ((y,p)::(x++z)) := ew ▸ List.perm_middle
  have now := op.pop (a.move pt pw)
  have hh : (graph ts w).Perm (graph (b::(s++t)) ((y,p)::(x++z))) :=
    (pt.flatMap_right Panel.arcs).append (pw.map Prod.swap)
  have sub : arcs (s++t) ⊆ arcs ts := fun _ he =>
    (pt.flatMap_right Panel.arcs).mem_iff.mpr (List.mem_append_right _ he)
  have miss : Missing I (s++t) := by
    rintro u hu ⟨v,hv⟩
    obtain ⟨j,ej,hj⟩ := hm u hu ⟨v,sub hv⟩
    exact ⟨_,ej,fun h => hj (sub h)⟩
  obtain ⟨os,ks,l,perm,inside,lower,cnt⟩ := now.strip g hi miss
  refine ⟨b::os,ks,l,pt.trans (.cons _ perm),inside,lower,?_⟩
  exact (hh.filter (fun e => decide (Within I e))).length_eq.trans
    ((inner_count op hp _ _).trans cnt)
termination_by ts.length
decreasing_by rw [et]; simp

theorem Patch.internal_count (_a : Patch U ts w) :
    (innerWord (Middle U ts w) (graph ts w)).length =
      hits (Middle U ts w) (Middle U ts w) (arcs ts) := by
  let I := Middle U ts w
  have hz : innerWord I (w.map Prod.swap) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨he,h1,h2⟩ := mem_inner.mp he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact (middle_iff.mp h2).2.1 (List.mem_map_of_mem hx)
  rw [graph,show innerWord I (arcs ts ++ w.map Prod.swap) =
      innerWord I (arcs ts) ++ innerWord I (w.map Prod.swap) from List.filter_append ..,hz,
    List.append_nil]
  unfold innerWord hits
  congr 2
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Leaves
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Light (l : List Arc) (p : ℂ) := ∀ x y, (p,x) ∈ l → (p,y) ∈ l → x=y

def tiny (U : Finset ℂ) (l : List Arc) :=
  U.filter fun p => Light l p ∧ ∀ q, (p,q) ∈ l → Light l q

theorem Balanced.tiny_next (b : Balanced ts w) (a : Patch U ts w)
    (hp : p ∈ tiny U (graph ts w)) (he : (p,q) ∈ graph ts w) :
    q ∈ tiny U (graph ts w) := by
  obtain ⟨_,l,n⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨(a.both _ he).2,n _ he,?_⟩
  intro r hr
  rw [(n _ he) r p hr (b.flip _ he)]
  exact l

theorem middle_heavy (a : Patch U ts w) (hp : p ∈ Middle U ts w) :
    ¬Light (graph ts w) p := by
  obtain ⟨q,hq⟩ := interior_fan a.bal (a.interior hp) (middle_iff.mp hp).2.2
  obtain ⟨r,f,_,hr⟩ := arc_info hq
  exact fun l => f.cycle.edge.ne (l q r (List.mem_append_left _ hq)
    (a.bal.flip (r,p) (List.mem_append_left _ hr)))

theorem tiny_cost (a : Patch U ts w) (hm : (Middle U ts w).Nonempty) :
    (tiny U (graph ts w)).card + 2 + ts.length + w.length ≤ 2*U.card := by
  let D := tiny U (graph ts w)
  obtain ⟨x,hx⟩ := hm
  have no : x ∉ D := fun h => middle_heavy a hx (mem_filter.mp h).2.1
  let f := fun p => if p ∈ D then p else x
  have sub : insert x D ⊆ U.image f := by
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact mem_image.mpr ⟨_,(middle_iff.mp hx).1,by simp [f]⟩
    exact mem_image.mpr ⟨p,(mem_filter.mp h).1,by simp [f,h]⟩
  have loc (e : Arc) (he : e ∈ breaks ts w f) : e.1 ∈ D := by
    obtain ⟨he,ne⟩ := mem_filter.mp he
    by_contra h
    have n : e.2 ∉ D := fun h' => h (a.bal.tiny_next a h' (a.bal.flip e (mem_darts.mp he)))
    exact ne (by simp [f,h,n])
  have le : (breaks ts w f).card ≤ D.card := by
    apply card_le_card_of_injOn Prod.fst loc
    rintro ⟨p,q⟩ hp ⟨r,s⟩ hr h
    change p=r at h
    subst r
    exact Prod.ext rfl ((mem_filter.mp (loc _ hp)).2.1 q s
      (mem_darts.mp (mem_filter.mp hp).1) (mem_darts.mp (mem_filter.mp hr).1))
  have hh := card_le_card sub
  rw [card_insert_of_notMem no] at hh
  have := a.colors f
  change D.card+2+_+_ ≤ _
  omega

def mult (w : List Arc) (p : ℂ) := (w.map Prod.fst).count p

theorem one_target {l : List Arc} (f : Arc → ℂ)
    (hh : (l.map f).count p ≤ 1) {e z : Arc}
    (he : e ∈ l) (hz : z ∈ l) (h1 : f e=p) (h2 : f z=p) : e=z := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp he
  have perm : (u++e::v).Perm (e::(u++v)) := List.perm_middle
  rw [(perm.map f).count_eq,List.map_cons,h1,List.count_cons_self] at hh
  rcases List.mem_cons.mp (perm.mem_iff.mp hz) with h|h
  · exact h.symm
  have : 0 < ((u++v).map f).count p := List.count_pos_iff.mpr (List.mem_map.mpr ⟨_,h,h2⟩)
  omega

theorem light_bridge (g : Regular S h) (a : Patch U ts w) (hd : mult w p ≤ 1)
    (he : (p,q) ∈ w) (hr : (q,p) ∈ w) :
    Light (graph ts w) p := by
  have miss (x y : ℂ) (h : (x,y) ∈ w) : (y,x) ∉ arcs ts := fun hm =>
    (List.nodup_append.mp a.bal.unique).2.2 _ hm _ (List.mem_map.mpr ⟨_,h,rfl⟩) rfl
  have hi : (w.map Prod.snd).count p ≤ 1 := by rw [← a.bal.ends.count_eq]; exact hd
  have all (x : ℂ) (hx : (p,x) ∈ graph ts w) : x=q := by
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨z,hz,hn⟩ := fan_gap g (a.bal.side he) (miss _ _ hr) ⟨x,h⟩
      have hh := one_target Prod.snd hi (a.bal.on_rim hz hn) hr rfl rfl
      exact False.elim (miss _ _ he (hh ▸ hz))
    exact congrArg Prod.fst (one_target Prod.snd hi ((mem_flip _).mp h) hr rfl rfl)
  exact fun x y hx hy => (all x hx).trans (all y hy).symm

def roots (w : List Arc) := (w.map Prod.fst).toFinset
def busy (w : List Arc) := w.filter fun e => decide (2 ≤ mult w e.1)

theorem busy_count (w : List Arc) :
    (busy w).length + 2*(roots w).card ≤ 2*w.length := by
  let b := fun p => 2 ≤ mult w p
  have count (v : List Arc) (sub : v ⊆ w) :
      (v.filter fun e => decide (b e.1)).length =
      ∑ x ∈ roots w, (if b x then (v.map Prod.fst).count x else 0) := by
    induction v with
    | nil => simp
    | cons a l ih =>
      specialize ih (fun _ he => sub (List.mem_cons_of_mem _ he))
      have ha : a.1 ∈ roots w := List.mem_toFinset.mpr (List.mem_map_of_mem (sub (by simp)))
      have point (x : ℂ) :
          (if b x then ((a::l).map Prod.fst).count x else 0) =
          (if b x then (l.map Prod.fst).count x else 0) +
          (if a.1=x then (if b a.1 then 1 else 0) else 0) := by
        rw [List.map_cons,List.count_cons]
        by_cases h : a.1=x
        · subst x; simp; split <;> simp_all
        simp [h]
      simp_rw [point]
      rw [sum_add_distrib,sum_ite_eq,ite_eq_left ha,← ih]
      by_cases hb : b a.1 <;> simp [hb]
  have hh := Finset.sum_le_sum (s:=roots w) (f:=fun x =>
    (if b x then (w.map Prod.fst).count x else 0)+2)
    (g:=fun x => 2*(w.map Prod.fst).count x) (by
      intro x hx
      have := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
      unfold b mult
      split <;> omega)
  rw [sum_add_distrib,← count w (fun _ h => h),sum_const,smul_eq_mul,← Finset.mul_sum,
    roots,List.sum_toFinset_count_eq_length,List.length_map,mul_comm _ 2] at hh
  exact hh

end GroemerDisks.Plane.Net
end

-- GroemerDisks.OuterCount
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def outer (U : Finset ℂ) (ts : List (Panel S h)) (w : List Arc) :=
  (arcs ts).filter (exteriorArc (Middle U ts w))

theorem cover_basic : U ⊆ Middle U ts w ∪ tiny U (graph ts w) ∪ roots w := by
  intro p hp
  by_cases hr : p ∈ w.map Prod.fst
  · exact mem_union_right _ (List.mem_toFinset.mpr hr)
  apply mem_union_left
  by_cases ho : Occupied ts w p
  · exact mem_union_left _ (middle_iff.mpr ⟨hp,hr,ho⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hp,fun x _ h _ => False.elim (ho ⟨x,h⟩),
    fun x h => False.elim (ho ⟨x,h⟩)⟩)

theorem cover_sharp (g : Regular S h) (a : Patch U ts w) :
    U ⊆ Middle U ts w ∪ tiny U (graph ts w) ∪ roots (outer U ts w) ∪
      roots (busy w) ∪ ((busy w).map Prod.snd).toFinset := by
  intro p hp
  rcases mem_union.mp (cover_basic (ts:=ts) (w:=w) hp) with h|h
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
  obtain ⟨⟨x,q⟩,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have hx : x ∉ Middle U ts w := fun hm => (middle_iff.mp hm).2.1 (List.mem_toFinset.mp h)
  have hq : q ∉ Middle U ts w := fun hm => (middle_iff.mp hm).2.1
    (a.bal.ends.mem_iff.mpr (List.mem_map.mpr ⟨_,he,rfl⟩))
  have hh : (x,q) ∈ graph ts w := a.bal.flip (q,x) (List.mem_append_right _
    ((mem_flip _).mpr he))
  rcases List.mem_append.mp hh with ha|ha
  · have ho : (x,q) ∈ outer U ts w := List.mem_filter.mpr
      ⟨ha,(show exteriorArc (Middle U ts w) (x,q)=true from by simp [exteriorArc,hx,hq])⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,ho,rfl⟩))))
  have hr := (mem_flip _).mp ha
  by_cases dx : 2 ≤ mult w x
  · have hb : (x,q) ∈ busy w := List.mem_filter.mpr ⟨he,decide_eq_true dx⟩
    exact mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,hb,rfl⟩)))
  by_cases dq : 2 ≤ mult w q
  · have hb : (q,x) ∈ busy w := List.mem_filter.mpr ⟨hr,decide_eq_true dq⟩
    exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hb,rfl⟩))
  have l := light_bridge g a (by omega) he hr
  have l' := light_bridge g a (by omega) hr he
  have ht : x ∈ tiny U (graph ts w) :=
    mem_filter.mpr ⟨hp,l,fun y hy => by rw [l y q hy hh]; exact l'⟩
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ ht)))

theorem roots_le (w : List Arc) : (roots w).card ≤ w.length := by
  simpa only [roots,List.length_map] using (w.map Prod.fst).toFinset_card_le

/-- Counting the distinct boundary sites with the Euler allowance for
disconnected layers, including singleton and isolated two-site components. -/
theorem outer_count (g : Regular S h) (a : Patch U ts w) {b : ℕ}
    (hb : Price U ts w b) (hm : (Middle U ts w).Nonempty) :
    U.card ≤ (Middle U ts w).card + b ∧
    6*U.card ≤ 6*(Middle U ts w).card+4*b+w.length+(outer U ts w).length := by
  let M := Middle U ts w
  let D := tiny U (graph ts w)
  let O := roots (outer U ts w)
  let J := roots (busy w)
  let K := ((busy w).map Prod.snd).toFinset
  have h1 := (card_le_card (cover_basic (U:=U) (ts:=ts) (w:=w))).trans (card_union_le ..)
  have h2 := (card_le_card (cover_sharp g a)).trans (card_union_le ..)
  have h3 := card_union_le M D
  have h4 := card_union_le (M ∪ D) O
  have h5 := card_union_le (M ∪ D ∪ O) J
  have h6 : K.card ≤ (busy w).length := by
    simpa only [List.length_map] using ((busy w).map Prod.snd).toFinset_card_le
  have h7 := tiny_cost a hm
  have h8 := busy_count w
  have h9 := roots_le (outer U ts w)
  have h10 := roots_le (busy w)
  have h11 := roots_le w
  unfold Price at hb
  dsimp only [M,D,O,J,K] at *
  constructor <;> omega

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Heat
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

theorem inside_exact (hi : Inside I ts) :
    (∑ x ∈ I, (ts.map (angleAt x)).sum) =
      hits I S (arcs ts) * (π/3) := by
  induction ts with
  | nil => simp [arcs,hits]
  | cons a l ih =>
    have h1 := hi (a.p,a.q) (by simp [Panel.arcs])
    have h2 := hi (a.q,a.r) (by simp [Panel.arcs])
    specialize ih (fun e he => hi e (List.mem_append_right _ he))
    have hp : a.p ∈ I := h1.1
    have hq : a.q ∈ I := h1.2
    have hr : a.r ∈ I := h2.2
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,arcs_cons,hits_append,ih,
      Nat.cast_add]
    have he : (∑ x ∈ I, angleAt x a)=π := by
      simp only [angleAt,markAt,sum_add_distrib,sum_ite_eq,hp,hq,hr,ite_true]
      linarith [a.t.sum]
    have hc : hits I S a.arcs=3 := by
      simp [hits,Panel.arcs,hp,hq,hr,a.cell.first,a.cell.second,a.cell.third]
    rw [he,hc]; push_cast; ring

theorem hits_perm (I B : Finset ℂ) {l k : List Arc} (p : l.Perm k) :
    hits I B l = hits I B k := (p.filter _).length_eq

theorem layer_price (a : Patch U ts w) (hi : Middle U ts w = I)
    {old kept : List (Panel S h)} (p : ts.Perm (old++kept)) (h : Inside I kept) :
    ((6*I.card - hits I S (arcs ts) : ℕ):ℝ)*(π/3) ≤ errSum (tris old) := by
  have hh := Finset.sum_le_sum (s:=I) (fun x hx =>
    full_turn a.bal (a.interior (hi.symm ▸ hx)) (middle_iff.mp (hi.symm ▸ hx)).2.2)
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  have pe (x : ℂ) := (p.map (angleAt x)).sum_eq
  simp only [pe,List.map_append,List.sum_append,sum_add_distrib,inside_exact h] at hh
  rcases le_total (hits I S (arcs ts)) (6*I.card) with l|l
  · have hperm : (arcs ts).Perm (arcs old ++ arcs kept) := by
      unfold arcs; rw [← List.flatMap_append]; exact p.flatMap_right _
    rw [Nat.cast_sub l,hits_perm _ _ hperm,hits_append]
    push_cast
    linarith [marked_sum old I]
  rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero,zero_mul]
  exact err_nonneg _

theorem sum_error {old kept : List (Panel S h)} (p : ts.Perm (old++kept)) :
    errSum (tris ts) = errSum (tris old) + errSum (tris kept) := by
  have hh := ((p.map fun a => a.t.face).map Face.dev).sum_eq
  rw [List.map_append,List.map_append,List.sum_append] at hh
  exact hh

theorem Patch.nonempty_word (a : Patch U ts w) (hm : (Middle U ts w).Nonempty) :
    w ≠ [] := by
  rintro rfl
  obtain ⟨x,hx⟩ := hm
  obtain ⟨q,hq⟩ := interior_fan a.bal (a.interior hx) (middle_iff.mp hx).2.2
  have hp : 0 < ts.length := by
    cases ts with
    | nil => simp [arcs] at hq
    | cons => simp
  have hc := a.bal.sum cross
  simp only [graph,List.map_nil,List.append_nil] at hc
  have hf := flip_cross (arcs ts)
  rw [List.map_map] at hf
  have he : ((arcs ts).map cross).sum= -((arcs ts).map cross).sum := hc.trans hf
  rw [internal_area] at he
  linarith [surface_pos hp]

theorem Patch.shrink (a : Patch U ts w) (hm : (Middle U ts w).Nonempty) :
    (Middle U ts w).card < U.card := by
  apply card_lt_card
  refine ⟨middle_sub,?_⟩
  intro sub
  obtain ⟨⟨p,q⟩,he⟩ := List.exists_mem_of_ne_nil w (a.nonempty_word hm)
  have hp := (a.both (q,p) (List.mem_append_right _ ((mem_flip _).mpr he))).2
  exact (middle_iff.mp (sub hp)).2.1 (List.mem_map.mpr ⟨_,he,rfl⟩)

theorem no_middle (a : Patch U ts w) (hn : U.Nonempty) {b : ℕ} (hb : Price U ts w b)
    (hm : ¬(Middle U ts w).Nonempty) : U.card ≤ b ∨ U.card=1 ∧ b=0 := by
  unfold Price at hb
  have hu := card_pos.mpr hn
  let Z := U.filter fun x => ¬Occupied ts w x
  have cover : U ⊆ Z ∪ roots w := by
    intro p hp
    by_cases h : Occupied ts w p
    · have hx : p ∈ w.map Prod.fst := by_contra fun h' =>
        hm ⟨p,middle_iff.mpr ⟨hp,h',h⟩⟩
      exact mem_union_right _ (List.mem_toFinset.mpr hx)
    exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
  have hsize := (card_le_card cover).trans (card_union_le ..)
  have hw := roots_le w
  by_cases he : ∃ x ∈ U, Occupied ts w x
  · obtain ⟨x,hx,ho⟩ := he
    let f := fun p => if p ∈ Z then p else x
    have mono : Mono (graph ts w) f := by
      rintro ⟨p,q⟩ he
      have np : p ∉ Z := fun h => (mem_filter.mp h).2 ⟨q,he⟩
      have nq : q ∉ Z := fun h => (mem_filter.mp h).2 ⟨p,a.bal.flip _ he⟩
      simp [f,np,nq]
    have sub : insert x Z ⊆ U.image f := by
      intro p hp
      rcases mem_insert.mp hp with rfl|hh
      · exact mem_image.mpr ⟨_,hx,by simp [f]⟩
      exact mem_image.mpr ⟨p,(mem_filter.mp hh).1,by simp [f,hh]⟩
    have hh := card_le_card sub
    have no : x ∉ Z := fun h => (mem_filter.mp h).2 ho
    rw [card_insert_of_notMem no] at hh
    have := a.chi f mono
    omega
  have mono : Mono (graph ts w) id := by
    rintro ⟨p,q⟩ hp
    exact False.elim (he ⟨p,a.sites _ hp,q,hp⟩)
  have hh := a.chi id mono
  rw [Finset.image_id] at hh
  omega

end GroemerDisks.Plane.Net
end

-- GroemerDisks.LayersFromSites
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

theorem Patch.next (g : Regular S h) (a : Patch U ts w) (hm : (Middle U ts w).Nonempty)
    {b : ℕ} (hb : Price U ts w b) :
    ∃ (kept : List (Panel S h)) (v : List Arc) (c k : ℕ),
      Patch (Middle U ts w) kept v ∧ Price (Middle U ts w) kept v c ∧
      U.card ≤ (Middle U ts w).card+b ∧ c+6 ≤ b+k ∧
      k*(π/3) + errSum (tris kept) ≤ errSum (tris ts) := by
  let I := Middle U ts w
  obtain ⟨old,kept,v,perm,hi,child,cnt⟩ := a.strip g middle_sub a.missing
  obtain ⟨c,hc⟩ := child.price hm
  obtain ⟨size,edge⟩ := outer_count g a hb hm
  refine ⟨kept,v,c,6*I.card-hits I S (arcs ts),child,hc,size,?_,?_⟩
  · have hE := exact_hits ts I
    rw [a.internal_count] at cnt
    unfold Price at hb hc
    unfold outer at edge
    unfold I at *
    omega
  rw [sum_error perm]
  exact add_le_add_left (layer_price a rfl perm hi) _

/-- The recursive planar estimate for genuine finite point data. It holds
even when a layer has multiple connected components, with the allowance
3n-3-E computed from the whole surviving graph. -/
theorem layers_of_patch (g : Regular S h) {U : Finset ℂ}
    {ts : List (Panel S h)} {w : List Arc} {b : ℕ} (a : Patch U ts w)
    (hn : U.Nonempty) (hb : Price U ts w b) :
    ∃ r, Layers U.card b r ∧ (r:ℝ)*(π/3) ≤ errSum (tris ts) := by
  by_cases hm : (Middle U ts w).Nonempty
  · obtain ⟨ks,v,c,k,child,price,sz,step,cost⟩ := a.next g hm hb
    obtain ⟨r,l,he⟩ := layers_of_patch g child hm price
    have small := a.shrink hm
    refine ⟨k+r,?_,?_⟩
    · have hle : U.card - (Middle U ts w).card ≤ b := by omega
      have hL := Layers.peel l hle step
      rw [Nat.sub_add_cancel small.le] at hL
      exact hL
    rw [Nat.cast_add,add_mul]
    linarith
  refine ⟨0,?_,by simpa using err_nonneg (tris ts)⟩
  rcases no_middle a hn hb hm with h|⟨h,rfl⟩
  · exact .outside _ _ h
  rw [h]
  exact .point
termination_by U.card
decreasing_by exact a.shrink hm

/-- No shape, gluing or fan hypothesis. The Euler count suffices together
with the component inequality for the actual trimmed drawing. -/
theorem Patch.reach (g : Regular S h) (hn : 2 ≤ S.card) (a : Patch S ts w)
    (he : ts.length + w.length + 2 = 2*S.card) : Reach ts w := by
  have hp : Price S ts w w.length := by unfold Price; omega
  obtain ⟨r,l,price⟩ := layers_of_patch g a (Finset.card_pos.mp (by omega)) hp
  have he := floor_bound (threshold_bounds hn).1 (isoperimetric l)
  have hc : (threshold S.card:ℝ) ≤ w.length+(r:ℝ) := by exact_mod_cast he
  have hpay := mul_le_mul_of_nonneg_left price scale_pos.le
  unfold Reach
  linarith [congrArg (fun x => x*(r:ℝ)) scale_pi]

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Tours
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Route (p : ℂ) : List Arc → ℂ → Prop
  | [], q => p=q
  | e::l, q => p=e.1 ∧ Route e.2 l q

def Tour (w : List Arc) := ∃ p, Route p w p

theorem route_append (p q : ℂ) (w v : List Arc) :
    Route p (w++v) q ↔ ∃ z, Route p w z ∧ Route z v q := by
  induction w generalizing p with
  | nil => simp [Route]
  | cons e l ih =>
    simp only [List.cons_append,Route,ih]
    exact ⟨fun ⟨hp,z,hz,hq⟩ => ⟨z,⟨hp,hz⟩,hq⟩,fun ⟨z,⟨hp,hz⟩,hq⟩ => ⟨hp,z,hz,hq⟩⟩

theorem Tour.cycle (a : Tour (w++v)) : Tour (v++w) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨z,hz,hp⟩ := (route_append ..).mp hp
  exact ⟨z,(route_append ..).mpr ⟨p,hp,hz⟩⟩

theorem tour_cons : Tour ((p,q)::w) ↔ Route q w p := by simp [Tour,Route]

theorem Tour.cut (h : Tour ((p,q)::w)) (r : ℂ) : Tour (detour p q r w) := by
  rw [detour,tour_cons,Route]
  exact ⟨rfl,tour_cons.mp h⟩

theorem assemble_rotate {ts : List Tri} (h : Assembly ts ((v++w).map vec)) :
    Assembly ts ((w++v).map vec) := by
  rw [List.map_append] at h ⊢
  exact Assembly.cycle h

theorem glue_triangle {ts : List Tri} {u v z : ℂ} {a : Tri} {l : List ℂ}
    (hv : v ≠ 0) (hz : z ≠ 0) (h : Assembly [a] [u,v,z])
    (k : Assembly ts ((-z)::(-v)::l)) : Assembly (a::ts) (u::l) := by
  have hh : Assembly (a::ts) ([u,v] ++ z::(-z)::(-v)::l) := Assembly.join h k
  have h1 := Assembly.erase hz (Assembly.cycle (a:=[u,v]) (b:=z::(-z)::(-v)::l) hh)
  have h2 : Assembly (a::ts) ((-v)::l++[u]++[v]) := by
    change Assembly (a::ts) ((-v)::(l ++ [u,v])) at h1
    simpa using h1
  have h3 := Assembly.cycle (a:=(-v)::l++[u]) (b:=[v]) h2
  have h4 := Assembly.erase hv h3
  exact Assembly.cycle (a:=l) (b:=[u]) h4

theorem Opening.glue {a : Panel S h} (o : Opening a p q r)
    (h : Assembly (ts.map Panel.t) ((detour p q r w).map vec)) :
    Assembly ((a::ts).map Panel.t) (((p,q)::w).map vec) := by
  apply glue_triangle (v:=r-q) (z:=p-r) (sub_ne_zero.mpr o.cell.cycle.edge.ne.symm)
    (sub_ne_zero.mpr o.cell.cycle.cycle.edge.ne.symm) o.word
  rw [neg_sub,neg_sub]
  exact h

theorem Balanced.rim_unique (b : Balanced ts w) : w.Nodup :=
  List.Nodup.of_map _ (List.nodup_append.mp b.unique).2.1

theorem Balanced.tree_flip (b : Balanced ([] : List (Panel S h)) w) (he : (p,q) ∈ w) :
    (q,p) ∈ w := by
  have hf := b.flip (q,p) (List.mem_append_right _ ((mem_flip _).mpr he))
  exact (mem_flip _).mp hf

theorem tree_leaf (a : Patch U ([] : List (Panel S h)) w) (hne : w ≠ []) :
    ∃ p q, (q,p) ∈ w ∧ mult w p ≤ 1 := by
  have hs : roots w ⊆ U := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact (a.both e.swap (List.mem_append_right _ (List.mem_map_of_mem he))).2
  have hw : innerWord (roots w) w=w := by
    apply List.filter_eq_self.mpr
    rintro ⟨p,q⟩ he
    apply decide_eq_true
    exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,he,rfl⟩),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,a.bal.tree_flip he,rfl⟩)⟩
  have h1 := a.restrict hs (by simp [Inside,arcs])
  rw [hw] at h1
  have h2 := h1.chi (fun _ => 0) (fun _ _ => rfl)
  have h3 : (roots w).Nonempty := by
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil w hne
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem he)⟩
  have h4 := card_pos.mpr (h3.image (fun _ => (0:ℂ)))
  by_contra! bad
  have hh : ∑ _ ∈ roots w, 2 ≤ ∑ x ∈ roots w, (w.map Prod.fst).count x := by
    apply sum_le_sum
    intro x hx
    obtain ⟨⟨p,q⟩,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact bad p q (a.bal.tree_flip he)
  rw [sum_const,smul_eq_mul,roots,List.sum_toFinset_count_eq_length,List.length_map] at hh
  unfold roots at *
  omega

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Gluing
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

theorem prune (a : Patch U ([] : List (Panel S h)) ((q,p)::(p,q)::w))
    (hm : mult ((q,p)::(p,q)::w) p ≤ 1) :
    Patch (U.erase p) ([] : List (Panel S h)) w := by
  have hb := a.bal.ends.count_eq p
  have ne := (a.bal.side (show (q,p) ∈ (q,p)::(p,q)::w by simp)).ne
  unfold mult at hm
  simp [ne] at hm hb
  have h1 : p ∉ w.map Prod.fst := List.count_eq_zero.mp (by omega)
  have h2 : p ∉ w.map Prod.snd := List.count_eq_zero.mp (by omega)
  have he : innerWord (U.erase p) w=w := by
    apply List.filter_eq_self.mpr
    intro e he
    have hh := a.both e.swap (List.mem_append_right _ (List.mem_map_of_mem
      (show e ∈ (q,p)::(p,q)::w by simp [he])))
    exact decide_eq_true (show Within _ _ from
      ⟨mem_erase.mpr ⟨fun h => h1 (List.mem_map.mpr ⟨_,he,h⟩),hh.2⟩,
       mem_erase.mpr ⟨fun h => h2 (List.mem_map.mpr ⟨_,he,h⟩),hh.1⟩⟩)
  have hc := a.restrict (erase_subset p U) (by simp [Inside,arcs])
  have eq : innerWord (U.erase p) ((q,p)::(p,q)::w)=w := by
    simp [innerWord,Within] at he ⊢
    exact he
  rw [eq] at hc
  exact hc

theorem tree_glue (hs : separated S) {U : Finset ℂ} {w : List Arc}
    (a : Patch U ([] : List (Panel S h)) w) (ht : Tour w) :
    Assembly [] (w.map vec) := by
  by_cases h : w=[]
  · subst w; exact .empty
  obtain ⟨p,q,he,hm⟩ := tree_leaf a h
  obtain ⟨s,t,hw⟩ := List.mem_iff_append.mp he
  have pw : w.Perm ((q,p)::(t++s)) := by
    rw [hw]; exact List.perm_middle.trans (.cons _ List.perm_append_comm)
  have hh : Tour ((q,p)::(t++s)) := by
    rw [hw] at ht
    exact ht.cycle
  have ha := a.move (.refl _) pw
  have h1 := ha.bal.tree_flip (List.mem_cons_self ..)
  have h2 : mult ((q,p)::(t++s)) p ≤ 1 := by
    unfold mult; rw [← (pw.map Prod.fst).count_eq]; exact hm
  have hn := a.bal.side he
  have ht' := tour_cons.mp hh
  have h3 : ∃ l, t++s=(p,q)::l := by
    generalize (t++s)=l at ht' h1 h2
    cases l with
    | nil => exact False.elim (hn.ne.symm ht')
    | cons e l =>
      have hp : p=e.1 := ht'.1
      have heq := one_target Prod.fst h2 (show e ∈ (q,p)::e::l by simp) h1 hp.symm rfl
      exact ⟨l,by rw [heq]⟩
  obtain ⟨l,hl⟩ := h3
  rw [hl] at ha h2 ht'
  have ih := tree_glue hs (prune ha h2) ⟨q,ht'.2⟩
  have hz : 2 ≤ ‖p-q‖ := by rw [← dist_eq_norm]; exact hs _ hn.right _ hn.left hn.ne.symm
  rw [hw]
  apply assemble_rotate (w:=s) (v:=(q,p)::t)
  rw [List.cons_append,hl]
  have hg := Assembly.join (Assembly.pair (p-q) hz) ih
  rw [neg_sub] at hg
  exact hg
termination_by w.length
decreasing_by
  have h := pw.length_eq
  rw [hl] at h
  simp only [List.length_cons] at h
  omega

theorem exposed_exists (a : Patch U ts w) (hn : ts ≠ []) :
    ∃ p q, (p,q) ∈ arcs ts ∧ (p,q) ∈ w := by
  by_contra! bad
  have symm (p q) (he : (p,q) ∈ arcs ts) : (q,p) ∈ arcs ts :=
    by_contra fun h => bad p q he (a.bal.on_rim he h)
  have hu := (List.nodup_append.mp a.bal.unique).1
  have hp : (arcs ts).Perm ((arcs ts).map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup hu (hu.map Prod.swap_injective)).mpr
    rintro ⟨p,q⟩
    rw [mem_flip]
    exact ⟨symm p q,symm q p⟩
  have hh := (hp.map cross).sum_eq
  rw [flip_cross,internal_area] at hh
  linarith [surface_pos (List.length_pos_iff.mpr hn)]

/-- Every coherent tour of a patch is an assembly. This result permits
repeated vertices and edges traversed once in each direction. -/
theorem Patch.assemble (hs : separated S) {ts : List (Panel S h)} {w : List Arc}
    (a : Patch U ts w) (ht : Tour w) :
    Assembly (ts.map Panel.t) (w.map vec) := by
  by_cases hn : ts=[]
  · subst ts; exact tree_glue hs a ht
  obtain ⟨p,q,he,hw⟩ := exposed_exists a hn
  obtain ⟨b,hb,r,o⟩ := open_at he
  obtain ⟨s,t,et⟩ := List.mem_iff_append.mp hb
  obtain ⟨x,y,ew⟩ := List.mem_iff_append.mp hw
  have pt : ts.Perm (b::(s++t)) := et ▸ List.perm_middle
  have pw : w.Perm ((p,q)::(y++x)) := ew ▸
    List.perm_middle.trans (.cons _ List.perm_append_comm)
  rw [ew] at ht ⊢
  have tour : Tour ((p,q)::(y++x)) := ht.cycle
  have ih := Patch.assemble hs (o.pop (a.move pt pw)) (tour.cut r)
  apply assemble_rotate (w:=x) (v:=(p,q)::y)
  exact .order (o.glue ih) (pt.symm.map Panel.t)
termination_by ts.length
decreasing_by rw [et]; simp

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Bearings
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def bearing (e : Arc) := (vec e).arg
def along (t : ℝ) (x : ℂ) := cos t*x.re + sin t*x.im
def side (t : ℝ) (x : ℂ) := cos t*x.im - sin t*x.re
def key (e : Arc) := toLex (bearing e,along (bearing e) e.1)

variable {e f j : Arc}

theorem bearing_det (e : Arc) (x y : ℂ) :
    det (vec e) (x-y) = ‖vec e‖*(side (bearing e) x - side (bearing e) y) := by
  unfold bearing side
  rw [mul_sub,mul_sub,mul_sub,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  simp only [det,Complex.sub_im,Complex.sub_re]; ring

theorem bearing_dot (e : Arc) (x y : ℂ) :
    dot (vec e) (x-y) = ‖vec e‖*(along (bearing e) x - along (bearing e) y) := by
  unfold bearing along
  rw [mul_sub,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  simp only [dot,Complex.sub_im,Complex.sub_re]; ring

theorem polar_det (e f : Arc) :
    det (vec e) (vec f) = ‖vec e‖*‖vec f‖*sin (bearing f-bearing e) := by
  have h := bearing_det e f.2 f.1
  change det (vec e) (vec f)=_ at h
  rw [h,mul_assoc]
  congr 1
  unfold side
  rw [show cos (bearing e)*f.2.im-sin (bearing e)*f.2.re -
    (cos (bearing e)*f.1.im-sin (bearing e)*f.1.re) =
    cos (bearing e)*(vec f).im-sin (bearing e)*(vec f).re by
      simp only [vec,Complex.sub_im,Complex.sub_re]; ring]
  unfold bearing
  rw [sin_sub,mul_sub,← mul_assoc,← mul_assoc,Complex.norm_mul_sin_arg,
    Complex.norm_mul_cos_arg]; ring

theorem polar_dot (e f : Arc) :
    dot (vec e) (vec f) = ‖vec e‖*‖vec f‖*cos (bearing f-bearing e) := by
  have h := bearing_dot e f.2 f.1
  change dot (vec e) (vec f)=_ at h
  rw [h,mul_assoc]
  congr 1
  unfold along
  rw [show cos (bearing e)*f.2.re+sin (bearing e)*f.2.im -
    (cos (bearing e)*f.1.re+sin (bearing e)*f.1.im) =
    cos (bearing e)*(vec f).re+sin (bearing e)*(vec f).im by
      simp only [vec,Complex.sub_im,Complex.sub_re]; ring]
  unfold bearing
  rw [cos_sub,mul_add,← mul_assoc,← mul_assoc,Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg]; ring

theorem coord_eq (t : ℝ) {x y : ℂ} (ha : along t x = along t y)
    (hb : side t x = side t y) : x=y := by
  unfold along at ha
  unfold side at hb
  apply Complex.ext
  · linear_combination cos t*ha - sin t*hb - (x.re-y.re)*sin_sq_add_cos_sq t
  · linear_combination sin t*ha + cos t*hb - (x.im-y.im)*sin_sq_add_cos_sq t

theorem edge_data (he : e ∈ rim S) : HullSide S e.1 e.2 := mem_rim.mp he

theorem edge_norm (he : e ∈ rim S) : 0 < ‖vec e‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (edge_data he).ne.symm)

theorem supported (he : e ∈ rim S) {x : ℂ} (hx : x ∈ S) :
    side (bearing e) e.1 ≤ side (bearing e) x := by
  have hh : 0 ≤ det (vec e) (x-e.1) := (edge_data he).side x hx
  rw [bearing_det] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (edge_norm he))

theorem endpoint (he : e ∈ rim S) :
    side (bearing e) e.2=side (bearing e) e.1 ∧ along (bearing e) e.1 < along (bearing e) e.2 := by
  have h0 : det (vec e) (e.2-e.1)=0 := by simp [det,vec,mul_comm]
  rw [bearing_det] at h0
  have h1 : 0 < dot (vec e) (e.2-e.1) := len_pos (edge_data he).ne
  rw [bearing_dot] at h1
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (edge_norm he).ne'),
    sub_pos.mp (pos_of_mul_pos_right h1 (edge_norm he).le)⟩

theorem adjacent_site (he : e ∈ rim S) {x : ℂ} (hx : x ∈ S)
    (ha : side (bearing e) x=side (bearing e) e.1)
    (hb : along (bearing e) e.1 < along (bearing e) x) :
    along (bearing e) e.2 ≤ along (bearing e) x := by
  have h0 : det (vec e) (x-e.1)=0 := by rw [bearing_det,ha,sub_self,mul_zero]
  have hh := (edge_data he).short x hx h0
  change dot (vec e) (x-e.1) ≤ 0 ∨ dot (vec e) (e.2-e.1) ≤ dot (vec e) (x-e.1) at hh
  rw [bearing_dot,bearing_dot] at hh
  have := le_of_mul_le_mul_left
    (hh.resolve_left (mul_pos (edge_norm he) (sub_pos.mpr hb)).not_ge) (edge_norm he)
  linarith

theorem same_line (he : e ∈ rim S) (hf : f ∈ rim S) (eq : bearing e=bearing f) :
    side (bearing e) f.1=side (bearing e) e.1 ∧ side (bearing e) f.2=side (bearing e) e.1 := by
  have hh := supported hf (edge_data he).left
  have hh' := (endpoint hf).1
  rw [← eq] at hh hh'
  exact ⟨le_antisymm hh (supported he (edge_data hf).left),
    hh'.trans (le_antisymm hh (supported he (edge_data hf).left))⟩

theorem key_inj (he : e ∈ rim S) (hf : f ∈ rim S) (eq : key e=key f) : e=f := by
  obtain ⟨a,b⟩ := Prod.mk.inj (toLex.injective eq)
  rw [← a] at b
  have p := coord_eq _ b (same_line he hf a).1.symm
  have fwd := (endpoint hf).2
  rw [← a,← b] at fwd
  have h1 := adjacent_site he (edge_data hf).right (same_line he hf a).2 fwd
  have h2 := adjacent_site hf (edge_data he).right (same_line hf he a.symm).2
    (by rw [← a,← b]; exact (endpoint he).2)
  rw [← a] at h2
  exact Prod.ext p (coord_eq _ (le_antisymm h1 h2)
    ((endpoint he).1.trans (same_line he hf a).2.symm))

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Straight
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {e f j : Arc}

theorem angle_span {x : ℝ} (_h0 : 0 < x) (h1 : x < 2*π) (hs : 0 ≤ sin x) :
    x ≤ π := by
  by_contra! h
  have hh := sin_pos_of_pos_of_lt_pi (show 0 < x-π by linarith) (by linarith)
  rw [sin_sub_pi] at hh
  linarith

theorem equal_rays (he : e ∈ rim S) (hf : f ∈ rim S)
    (hz : det (vec e) (vec f)=0) (hp : 0 < dot (vec e) (vec f)) :
    bearing e=bearing f := by
  rw [polar_det] at hz
  rw [polar_dot] at hp
  have pos := mul_pos (edge_norm he) (edge_norm hf)
  have hs := (mul_eq_zero.mp hz).resolve_left pos.ne'
  have hc := pos_of_mul_pos_right hp pos.le
  have aux (x : ℝ) (h1 : 0 < x) (h2 : x < 2*π)
      (h3 : sin x=0) (h4 : 0 < cos x) : False := by
    rcases (angle_span h1 h2 h3.ge).eq_or_lt with h|h
    · rw [h,cos_pi] at h4; linarith
    exact (sin_pos_of_pos_of_lt_pi h1 h).ne' h3
  have he1 : -π < bearing e := Complex.neg_pi_lt_arg _
  have hf1 : -π < bearing f := Complex.neg_pi_lt_arg _
  have he2 : bearing e ≤ π := Complex.arg_le_pi _
  have hf2 : bearing f ≤ π := Complex.arg_le_pi _
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact aux _ (sub_pos.mpr h) (by linarith) hs hc
  apply aux (bearing e-bearing f) (sub_pos.mpr h) (by linarith)
  · rw [← neg_sub, sin_neg,hs,neg_zero]
  rw [← neg_sub,cos_neg]; exact hc

theorem aligned_det {t : ℝ} {p q : ℂ} (hz : side t q = side t p) (x : ℂ) :
    orient p q x = (along t q-along t p)*(side t x-side t p) := by
  simp only [orient,det,along,side,Complex.sub_im,Complex.sub_re] at hz ⊢
  linear_combination -(cos t*(x.re-p.re)+sin t*(x.im-p.im))*hz -
    ((q.re-p.re)*(x.im-p.im)-(q.im-p.im)*(x.re-p.re))*sin_sq_add_cos_sq t

theorem aligned_dot {t : ℝ} {p q : ℂ} (hz : side t q = side t p) (x : ℂ) :
    dot (q-p) (x-p) = (along t q-along t p)*(along t x-along t p) := by
  simp only [dot,along,side,Complex.sub_im,Complex.sub_re] at hz ⊢
  linear_combination (cos t*(x.im-p.im)-sin t*(x.re-p.re))*hz -
    ((q.re-p.re)*(x.re-p.re)+(q.im-p.im)*(x.im-p.im))*sin_sq_add_cos_sq t

def LastOnLine (S : Finset ℂ) (e : Arc) :=
  ∀ x ∈ S, side (bearing e) x=side (bearing e) e.1 →
    along (bearing e) x ≤ along (bearing e) e.2

theorem forward_edge (he : e ∈ rim S) (h : ¬LastOnLine S e) :
    ∃ j ∈ rim S, j.1=e.2 ∧ bearing j=bearing e := by
  unfold LastOnLine at h
  push Not at h
  let t := bearing e
  let A := S.filter fun x => side t x=side t e.1 ∧ along t e.2 < along t x
  obtain ⟨x,hx,h0,h1⟩ := h
  obtain ⟨y,hy,hm⟩ := A.exists_min_image (along t) ⟨x,mem_filter.mpr ⟨hx,h0,h1⟩⟩
  obtain ⟨hy,hy0,hy1⟩ := mem_filter.mp hy
  have hz := hy0.trans (endpoint he).1.symm
  have pos := sub_pos.mpr hy1
  have hr : (e.2,y) ∈ rim S := by
    apply mem_rim.mpr
    refine ⟨(edge_data he).right,hy,fun h => hy1.ne (congrArg _ h),?_,?_⟩
    · intro p hp
      rw [aligned_det hz]
      exact mul_nonneg pos.le (sub_nonneg.mpr ((endpoint he).1.le.trans (supported he hp)))
    intro p hp hh
    rw [aligned_det hz] at hh
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left pos.ne')
    rw [aligned_dot hz,aligned_dot hz]
    rcases le_or_gt (along t p) (along t e.2) with h|h
    · exact .inl (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr h))
    exact .inr (mul_le_mul_of_nonneg_left (sub_le_sub (hm p
      (mem_filter.mpr ⟨hp,eq.trans (endpoint he).1,h⟩)) le_rfl) pos.le)
  refine ⟨_,hr,rfl,(equal_rays he hr ?_ ?_).symm⟩
  · change det (vec e) (y-e.2) = 0
    rw [bearing_det,hz,sub_self,mul_zero]
  change 0 < dot (vec e) (y-e.2)
  rw [bearing_dot]
  exact mul_pos (edge_norm he) pos

theorem key_lt : key e < key f ↔ bearing e < bearing f ∨
    bearing e=bearing f ∧ along (bearing e) e.1 < along (bearing f) f.1 :=
  Prod.Lex.lt_iff

theorem after_parallel (he : e ∈ rim S) (hf : f ∈ rim S) (h : key e < key f)
    (h0 : bearing e=bearing f) :
    along (bearing e) e.2 ≤ along (bearing e) f.1 := by
  have hh := ((key_lt.mp h).resolve_left h0.not_lt).2
  rw [← h0] at hh
  exact adjacent_site he (edge_data hf).left (same_line he hf h0).1 hh

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Wedge
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {e f j : Arc}

theorem at_tip (he : e ∈ rim S) {x : ℂ} (hx : x ∈ S) :
    0 ≤ det (vec e) (x-e.2) := by
  rw [bearing_det,(endpoint he).1]
  exact mul_nonneg (edge_norm he).le (sub_nonneg.mpr (supported he hx))

theorem at_base (he : e ∈ rim S) {x : ℂ} (hx : x ∈ S) :
    0 ≤ det (vec e) (x-e.1) := (edge_data he).side _ hx

theorem bend (he : e ∈ rim S) (hj : j ∈ rim S) (hp : j.1=e.2) :
    0 ≤ det (vec e) (vec j) := by
  change 0 ≤ det (vec e) (j.2-j.1)
  rw [hp]
  exact at_tip he (edge_data hj).right

theorem wedge_zero {u v w z : ℂ} (h : 0 ≤ det u w) (a : 0 < det u v)
    (b : 0 < det v w) (x : 0 ≤ det u z) (y : 0 ≤ det w z) (k : det v z ≤ 0) :
    det u z = 0 := by
  have eq : det u w * det v z = det v w * det u z + det u v * det w z := by
    unfold det; ring
  by_contra ne
  linarith [mul_nonpos_of_nonneg_of_nonpos h k,mul_nonneg a.le y,mul_pos b (lt_of_le_of_ne x (Ne.symm ne))]

theorem no_between (he : e ∈ rim S) (hj : j ∈ rim S) (hf : f ∈ rim S)
    (hp : j.1=e.2) (a : 0 < det (vec e) (vec f)) (b : 0 < det (vec f) (vec j)) :
    False := by
  have hz (x : ℂ) (hx : x ∈ S) (h : 0 ≤ det (vec f) (e.2-x)) : det (vec e) (x-e.2)=0 := by
    apply wedge_zero (bend he hj hp) a b (at_tip he hx)
    · rw [← hp]; exact at_base hj hx
    unfold det at h ⊢
    simp only [Complex.sub_im,Complex.sub_re] at h ⊢
    linarith
  have h1 := hz f.1 (edge_data hf).left (at_base hf (edge_data he).right)
  have h2 := hz f.2 (edge_data hf).right (at_tip hf (edge_data he).right)
  change 0 < det (vec e) (f.2-f.1) at a
  simp only [det,Complex.sub_re,Complex.sub_im] at a h1 h2
  linarith

theorem behind {u v z : ℂ} (hv : 0 < dot v v)
    (h : 0 ≤ det u v) (k : det u v=0 → dot u v ≤ 0)
    (ha : det v z=0) (hb : dot v z < 0) (hc : 0 ≤ det u z) (hu : 0 < dot u u) :
    det u z=0 ∧ 0 < dot u z := by
  have h1 : dot v v*det u z=dot v z*det u v+dot u v*det v z := by
    unfold det dot; ring
  have h2 : dot v v*dot u z=dot v z*dot u v-det u v*det v z := by
    unfold det dot; ring
  rw [ha,mul_zero,add_zero] at h1
  rw [ha,mul_zero,sub_zero] at h2
  have he : det u v=0 := by
    by_contra ne
    linarith [mul_nonneg hv.le hc,mul_neg_of_neg_of_pos hb (lt_of_le_of_ne h (Ne.symm ne))]
  rw [he,mul_zero] at h1
  refine ⟨(mul_eq_zero.mp h1).resolve_left hv.ne',?_⟩
  have hn : dot u v < 0 := by
    rcases (k he).eq_or_lt with h|h
    · have hh : dot u u*dot v v=dot u v^2+det u v^2 := by unfold dot det; ring
      rw [h,he] at hh
      linarith [mul_pos hu hv]
    exact h
  exact pos_of_mul_pos_right (h2.symm ▸ mul_pos_of_neg_of_neg hb hn) hv.le

theorem first_on_line (he : e ∈ rim S) (hj : j ∈ rim S) (hp : j.1=e.2)
    (hl : LastOnLine S e) (hne : bearing e ≠ bearing j) :
    ∀ x ∈ S, side (bearing j) x=side (bearing j) j.1 →
      along (bearing j) j.1 ≤ along (bearing j) x := by
  intro x hx hh
  by_contra! h
  have h0 : det (vec j) (x-e.2)=0 := by rw [← hp,bearing_det,hh,sub_self,mul_zero]
  have h1 : dot (vec j) (x-e.2)<0 := by
    rw [← hp,bearing_dot]
    exact mul_neg_of_pos_of_neg (edge_norm hj) (sub_neg.mpr h)
  have h2 := behind (len_pos (edge_data hj).ne) (bend he hj hp)
    (fun hz => le_of_not_gt (fun hh => hne (equal_rays he hj hz hh)))
    h0 h1 (at_tip he hx) (len_pos (edge_data he).ne)
  obtain ⟨a,b⟩ := h2
  rw [bearing_det,(endpoint he).1] at a
  rw [bearing_dot] at b
  exact (sub_pos.mp (pos_of_mul_pos_right b (edge_norm he).le)).not_ge
    (hl x hx (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (edge_norm he).ne')))

end GroemerDisks.Plane.Net
end

-- GroemerDisks.SortedTour
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {e f j : Arc}

theorem between_angles {x y z : ℝ} (h : -π < y) (k : z ≤ π)
    (xz : x < z) (zy : y ≠ z) (xy : x ≠ y)
    (hs : 0 ≤ sin (y-x)) (ht : y ≤ z) :
    0 < sin (z-x) ∧ 0 < sin (y-z) ∨ x<y := by
  rcases lt_or_gt_of_ne xy with lt|gt
  · exact .inr lt
  left
  have hp : y+2*π-x ≤ π := by
    apply angle_span (by linarith) (by linarith)
    rw [show y+2*π-x=y-x+2*π by ring,sin_add_two_pi]; exact hs
  have hy := lt_of_le_of_ne ht zy
  refine ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),?_⟩
  rw [← sin_add_two_pi]
  exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

theorem sector_sines {x y z : ℝ} (hx : -π < x) (hy0 : y ≤ π) (h : -π < y) (k : z ≤ π)
    (xz : x < z) (xy : x ≠ y) (hs : 0 ≤ sin (y-x)) (hy : ¬(x < y ∧ y ≤ z)) :
    0 < sin (z-x) ∧ 0 < sin (y-z) := by
  rcases lt_or_gt_of_ne xy with l|l
  · have zy : z < y := lt_of_not_ge fun le => hy ⟨l,le⟩
    have bound : y-x ≤ π := by
      apply angle_span (by linarith) _ hs
      linarith
    exact ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  have yz : y<z := l.trans xz
  exact (between_angles h k xz yz.ne xy hs yz.le).resolve_right l.not_gt

theorem next_key (b : Balanced ts (rim S)) (he : e ∈ rim S) (hf : f ∈ rim S)
    (lt : key e < key f) :
    ∃ j ∈ rim S, j.1=e.2 ∧ key e < key j ∧ key j ≤ key f := by
  by_cases hl : LastOnLine S e
  · obtain ⟨j,hj,hp⟩ := List.mem_map.mp
      (b.ends.mem_iff.mpr (List.mem_map.mpr ⟨e,he,rfl⟩) : e.2 ∈ (rim S).map Prod.fst)
    have no (z : Arc) (hz : z ∈ rim S) (le : along (bearing e) e.2 ≤ along (bearing e) z.1) :
        bearing e ≠ bearing z := by
      intro h
      have hh := hl z.2 (edge_data hz).right (same_line he hz h).2
      have hs := (endpoint hz).2
      rw [← h] at hs
      linarith
    have hne := no j hj (by rw [hp])
    have hf' : bearing e < bearing f := by
      rcases key_lt.mp lt with l|⟨eq,_⟩
      · exact l
      exact False.elim (no f hf (after_parallel he hf lt eq) eq)
    have both : bearing e < bearing j ∧ bearing j ≤ bearing f := by
      by_contra bad
      have h0 := bend he hj hp
      rw [polar_det] at h0
      obtain ⟨a,c⟩ := sector_sines (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
        (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _) hf' hne
        (nonneg_of_mul_nonneg_right h0 (mul_pos (edge_norm he) (edge_norm hj))) bad
      apply no_between he hj hf hp
      · rw [polar_det]; exact mul_pos (mul_pos (edge_norm he) (edge_norm hf)) a
      rw [polar_det]; exact mul_pos (mul_pos (edge_norm hf) (edge_norm hj)) c
    refine ⟨j,hj,hp,key_lt.mpr (.inl both.1),Prod.Lex.le_iff.mpr ?_⟩
    change bearing j < bearing f ∨ bearing j=bearing f ∧ along (bearing j) j.1 ≤ along (bearing f) f.1
    rcases both.2.eq_or_lt with eq|l
    · refine .inr ⟨eq,?_⟩
      rw [← eq]
      exact first_on_line he hj hp hl hne _ (edge_data hf).left (same_line hj hf eq).1
    exact .inl l
  obtain ⟨j,hj,hp,eq⟩ := forward_edge he hl
  refine ⟨j,hj,hp,key_lt.mpr (.inr ⟨eq.symm,by rw [eq,hp]; exact (endpoint he).2⟩),
    Prod.Lex.le_iff.mpr ?_⟩
  change bearing j < bearing f ∨ bearing j=bearing f ∧ along (bearing j) j.1 ≤ along (bearing f) f.1
  rw [eq,hp]
  rcases key_lt.mp lt with l|⟨h,_⟩
  · exact .inl l
  exact .inr ⟨h,by rw [← h]; exact after_parallel he hf lt h⟩

def InOrder (l : List Arc) := l.Pairwise fun a b => key a < key b

theorem ordered_path (b : Balanced ts (rim S)) (hw : w.Perm (rim S)) (order : InOrder w)
    (s : List Arc) {l : List Arc} (he : w=s++e::l) : ∃ q, Route e.1 (e::l) q := by
  induction l generalizing s e with
  | nil => exact ⟨e.2,rfl,rfl⟩
  | cons f l ih =>
    obtain ⟨q,hq⟩ := ih (s++[e]) (e:=f) (by simpa using he)
    rw [he] at hw
    unfold InOrder at order
    rw [he,List.pairwise_append] at order
    have ho := List.pairwise_cons.mp order.2.1
    have lt := ho.1 f (by simp)
    obtain ⟨j,hj,hp,low,high⟩ := next_key b
      (hw.mem_iff.mp (by simp : e ∈ s++e::f::l)) (hw.mem_iff.mp (by simp : f ∈ s++e::f::l)) lt
    have eq : j=f := by
      rcases List.mem_append.mp (hw.mem_iff.mpr hj) with hm|hm
      · exact False.elim (low.not_ge (order.2.2 _ hm _ (List.mem_cons_self ..)).le)
      rcases List.mem_cons.mp hm with rfl|hm
      · exact False.elim (lt_irrefl _ low)
      rcases List.mem_cons.mp hm with e|hm
      · exact e
      exact False.elim ((List.pairwise_cons.mp ho.2).1 _ hm |>.not_ge <| high)
    rw [eq] at hp
    exact ⟨q,rfl,hp ▸ hq⟩

end GroemerDisks.Plane.Net
end

-- GroemerDisks.RimWalk
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

theorem Route.sum {x y : ℂ} (h : Route x w y) :
    (w.map Prod.snd).sum-(w.map Prod.fst).sum=y-x := by
  induction w generalizing x with
  | nil =>
    change x=y at h
    simp [h]
  | cons e l ih =>
    rw [Route] at h
    rw [h.1,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    rw [show y-e.1=(y-e.2)+e.2-e.1 by abel,← ih h.2]
    abel

theorem ordered_tour (b : Balanced ts (rim S)) (hw : w.Perm (rim S)) (ho : InOrder w) :
    Tour w := by
  cases w with
  | nil => exact ⟨0,rfl⟩
  | cons e l =>
    obtain ⟨q,hq⟩ := ordered_path b hw ho [] (e:=e) (l:=l) rfl
    have hh := hq.sum
    rw [(hw.map _).sum_eq,(hw.map _).sum_eq,b.ends.sum_eq,sub_self] at hh
    have he := sub_eq_zero.mp hh.symm
    subst q
    exact ⟨_,hq⟩

theorem sorted_walk (g : Regular S h) (c : Complete ts) (hn : 2 ≤ S.card) :
    ∃ w : List Arc, w.Perm (rim S) ∧ Sorted (w.map vec) ∧ Tour w := by
  let le := fun a b : Arc => decide (key a ≤ key b)
  let l := (rim S).mergeSort le
  have hp : l.Perm (rim S) := List.mergeSort_perm _ _
  have hn' := hp.nodup_iff.mpr (rim_simple S)
  have aux := List.pairwise_mergeSort (le:=le)
    (by simp only [le,decide_eq_true_eq]; exact fun _ _ _ x y => x.trans y)
    (by intro a b; simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _)
    (rim S)
  have weak : l.Pairwise (fun a b => key a ≤ key b) := by
    simpa only [le,decide_eq_true_eq] using aux
  have strict : InOrder l := by
    apply (weak.and (List.nodup_iff_pairwise_ne.mp hn')).imp_of_mem
    intro a b ha hb h
    exact lt_of_le_of_ne h.1 (fun e => h.2 (key_inj (hp.mem_iff.mp ha) (hp.mem_iff.mp hb) e))
  refine ⟨l,hp,⟨?_,?_⟩,ordered_tour (c.balanced g) hp strict⟩
  · intro hh
    have ht := congrArg List.length hh
    rw [List.length_map,hp.length_eq,List.length_nil] at ht
    have := rim_length g hn
    omega
  rw [List.pairwise_map,List.pairwise_map]
  apply weak.imp
  intro a b h
  rcases Prod.Lex.le_iff.mp h with lt|⟨eq,_⟩
  · exact lt.le
  exact le_of_eq eq

/-- Carry a coherent cyclic order and the component bound through every
exposed obtuse deletion. -/
theorem reduce_walk (ts : List (Panel S h)) (w : List Arc) (a0 : Patch S ts w)
    (tour : Tour w) (hl : 2 ≤ w.length) :
    ∃ cut kept out, Reduced ts w cut kept out ∧ Patch S kept out ∧ Tour out := by
  have b := a0.bal
  by_cases hr : Ready ts
  · exact ⟨[],ts,w,⟨.refl _,.done _,b,hr,by simp,fun _ h => h,by simp,
      by simp [stretchSum]⟩,a0,tour⟩
  unfold Ready at hr
  push Not at hr
  obtain ⟨a,ha,hab,hx⟩ := hr
  have hu : (a.p,a.q) ∈ w := b.on_rim
    (List.mem_flatMap.mpr ⟨a,ha,by simp [Panel.arcs]⟩) hab
  obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp hu
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ha
  have pt : (s++a::t).Perm (a::(s++t)) := List.perm_middle
  have pw : (x++(a.p,a.q)::y).Perm ((a.p,a.q)::(y++x)) :=
    List.perm_middle.trans (.cons _ List.perm_append_comm)
  have hh := Patch.drop a (a0.move pt pw)
  have tt : Tour ((a.p,a.q)::(y++x)) := tour.cycle
  obtain ⟨cut,kept,out,u,patch,walk⟩ := reduce_walk (s++t) (splitAt a (y++x)) hh
    (tt.cut a.r) (by simp [splitAt])
  refine ⟨a::cut,kept,out,⟨pt.trans (.cons _ u.order),cut_step a x y hl hx.le u.changes,
    u.balance,u.finished,?_,fun _ h => u.sites _ (occupied_drop a pt pw b h),?_,?_⟩,patch,walk⟩
  · rw [u.count]
    simp [splitAt]; omega
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact hx.le
    exact u.angles _ h
  have per := ((pw.map vec).map fun z => ‖z‖).sum_eq
  change perimeter _ = perimeter _ at per
  rw [u.length,per,split_vec,List.map_cons,show vec (a.p,a.q)=a.t.u from a.ueq.symm,
    (a.t.remove _).2]
  simp only [stretchSum,List.map_cons,List.sum_cons]
  ring
termination_by ts.length
decreasing_by subst_vars; simp

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Universal
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

/-- Coordinate form of the sharp lower bound and rigidity assertion for
arbitrary finite systems of separated unit-disk centers. -/
theorem all_sites (hs : separated S) (hn : 2 ≤ S.card) : Claim S := by
  obtain ⟨h,g⟩ := regular_exists S
  obtain ⟨ts,c⟩ := panels_exist g hs
  obtain ⟨w,hw,sw,tour⟩ := sorted_walk g c hn
  have nonempty := Finset.card_pos.mp (show 0 < S.card by omega)
  have patch := (c.patch g nonempty).move (.refl _) hw.symm
  obtain ⟨cut,kept,out,r,a,t⟩ := reduce_walk ts w patch tour
    (by rw [hw.length_eq]; exact rim_length g hn)
  have reach := a.reach g hn (r.euler g c nonempty hw)
  have glued := a.assemble hs t
  exact r.finish g c hs hn hw sw (fun _ => reach) (fun _ _ _ => glued)

/-- No auxiliary drawing or combinatorial certificate in the inputs. -/
theorem disk_inequality (S : Finset ℂ) (hs : separated S) (hn : 2 ≤ S.card) :
    2*√3*((S.card:ℝ)-1) + (2-√3)*bestSteps S.card + π ≤
      hullArea S + hullLength S + π ∧
    (hullArea S + hullLength S + π =
      2*√3*((S.card:ℝ)-1) + (2-√3)*bestSteps S.card + π ↔ UnitMesh S (bestSteps S.card)) :=
  all_sites hs hn

theorem steps_121 : bestSteps 121=37 := by
  have hx : threshold 121 = 36 := by
    have ha : 38 ≤ Nat.sqrt (12*121-4) := Nat.le_sqrt'.mpr (by decide)
    have hb : Nat.sqrt (12*121-4) < 39 := Nat.sqrt_lt'.mpr (by decide)
    unfold threshold
    omega
  have ex : Exceptional 121 (threshold 121) := ⟨0,2,by rw [hx]; decide⟩
  rw [bestSteps,ite_eq_left ex,hx]

/-- The first exceptional lower bound, including arbitrary short hulls. -/
theorem all_121 (S : Finset ℂ) (hs : separated S) (hn : S.card=121) :
    74+203*√3+π ≤ objective S ∧ (objective S=74+203*√3+π ↔ UnitMesh S 37) := by
  have hh := all_sites hs (by omega)
  rw [Claim,hn,steps_121,first_value] at hh
  exact hh

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Subdivision
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def fee (e : Arc) := cross e / 2 + ‖vec e‖
def total (l : List Arc) := (l.map fee).sum

theorem total_append (l m : List Arc) : total (l++m) = total l+total m := by
  simp [total]

theorem total_rim (S : Finset ℂ) : objective S = total (rim S)+π := by
  have sum (l : List Arc) : total l = (l.map cross).sum/2 + perimeter (l.map vec) := by
    induction l with
    | nil => simp [total,perimeter]
    | cons a l ih =>
      simp only [total,perimeter,List.map_cons,List.sum_cons,fee] at ih ⊢
      linarith
  rw [sum]; rfl

theorem aligned_norm {t : ℝ} (he : side t q=side t p) (hl : along t p < along t q) :
    ‖q-p‖=along t q-along t p := by
  have hh := aligned_dot he q
  rw [dot_norm] at hh
  nlinarith [norm_nonneg (q-p),sub_pos.mpr hl]

def ahead (S : Finset ℂ) (t : ℝ) (p : ℂ) :=
  S.filter fun y => side t y=side t p ∧ along t p < along t y

theorem subdivide {t : ℝ} {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S)
    (he : side t q=side t p) (hl : along t p < along t q)
    (hs : ∀ x ∈ S, side t p ≤ side t x) :
    ∃ l : List Arc, Route p l q ∧ l ⊆ rim S ∧ total l=fee (p,q) := by
  obtain ⟨y,hy,hm⟩ := (ahead S t p).exists_min_image (along t)
    ⟨q,mem_filter.mpr ⟨hq,he,hl⟩⟩
  have hb := hm q (mem_filter.mpr ⟨hq,he,hl⟩)
  obtain ⟨hy,hy0,hy1⟩ := mem_filter.mp hy
  have pos := sub_pos.mpr hy1
  have hr : (p,y) ∈ rim S := by
    apply mem_rim.mpr
    refine ⟨hp,hy,fun h => hy1.ne (congrArg _ h),?_,?_⟩
    · intro x hx
      rw [aligned_det hy0]
      exact mul_nonneg pos.le (sub_nonneg.mpr (hs x hx))
    intro x hx hh
    rw [aligned_det hy0] at hh
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left pos.ne')
    rw [aligned_dot hy0,aligned_dot hy0]
    rcases le_or_gt (along t x) (along t p) with h|h
    · exact .inl (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr h))
    exact .inr (mul_le_mul_of_nonneg_left (sub_le_sub
      (hm x (mem_filter.mpr ⟨hx,eq,h⟩)) le_rfl) pos.le)
  rcases hb.eq_or_lt with h|h
  · have eq := coord_eq _ h (hy0.trans he.symm)
    subst y
    exact ⟨[(p,q)],⟨rfl,rfl⟩,by simp [List.subset_def,hr],by simp [total]⟩
  have he' := he.trans hy0.symm
  have hs' : ∀ x ∈ S, side t y ≤ side t x := fun x hx => hy0.trans_le (hs _ hx)
  have shrink : (ahead S t y).card < (ahead S t p).card := by
    apply card_lt_card
    constructor
    · intro x hx
      obtain ⟨hx,hz,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx,hz.trans hy0,hy1.trans hx'⟩
    intro he
    exact lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨hy,hy0,hy1⟩))).2.2
  obtain ⟨l,ht,sub,hc⟩ := subdivide hy hq he' h hs'
  refine ⟨(p,y)::l,⟨rfl,ht⟩,List.cons_subset.mpr ⟨hr,sub⟩,?_⟩
  change fee (p,y)+total l=_
  rw [hc]
  have ho := aligned_det hy0 q
  rw [he,sub_self,mul_zero] at ho
  simp only [fee,cross,vec,aligned_norm hy0 hy1,aligned_norm he' h,aligned_norm he hl]
  simp only [orient,det,Complex.sub_re,Complex.sub_im] at ho ⊢
  linarith
termination_by (ahead S t p).card
decreasing_by exact shrink

theorem elementary_chain (hp : p ∈ S) (hq : q ∈ S) (hh : ∀ x ∈ S, 0 ≤ orient p q x) :
    ∃ l : List Arc, Route p l q ∧ l ⊆ rim S ∧ total l=fee (p,q) := by
  by_cases he : p=q
  · subst q
    exact ⟨[],rfl,by simp,by simp [total,fee,cross,vec,det,mul_comm]⟩
  let e : Arc := (p,q)
  have pos : 0 < ‖vec e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
  have hz := bearing_det e q p
  change det (q-p) (q-p)=_ at hz
  rw [show det (q-p) (q-p)=0 by unfold det; ring] at hz
  have hu := len_pos he
  change 0 < dot (vec e) (q-p) at hu
  rw [bearing_dot] at hu
  apply subdivide hp hq (sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left pos.ne'))
    (sub_pos.mp (pos_of_mul_pos_right hu pos.le))
  intro x hx
  have h : 0 ≤ det (vec e) (x-p) := hh x hx
  rw [bearing_det] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h pos)

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Circuit
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Wide (S : Finset ℂ) := ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, orient a b c ≠ 0

theorem Wide.unique (hw : Wide S) (h1 : (p,q) ∈ rim S) (h2 : (p,r) ∈ rim S) : q=r := by
  by_contra ne
  obtain ⟨_,g⟩ := regular_exists S
  have a := mem_rim.mp h1
  have b := mem_rim.mp h2
  have h0 : orient p q r = 0 := by
    have hu := a.side r b.right
    have hv := b.side q a.right
    simp only [orient,det] at hu hv ⊢
    linarith
  have hd := opposite_line g (a.link g) (b.link g) (Ne.symm ne) h0
  have hn := len_pos a.ne
  have hp := len_pos b.ne
  have hn' : dot (q-p) (r-p)<0 := by
    rcases hd.eq_or_lt with eq|eq
    · have hh : dot (q-p) (q-p)*dot (r-p) (r-p) =
          dot (q-p) (r-p)^2 + orient p q r ^ 2 := by unfold dot orient det; ring
      rw [eq,h0] at hh
      linarith [mul_pos hn hp]
    exact eq
  have line (x) (hx : x ∈ S) : orient p q x=0 := by
    have he : dot (q-p) (q-p)*orient p r x = dot (q-p) (r-p)*orient p q x -
        dot (q-p) (x-p)*orient p q r := by unfold dot orient det; ring
    rw [h0,mul_zero,sub_zero] at he
    rcases (a.side x hx).eq_or_lt with h|h
    · exact h.symm
    linarith [mul_neg_of_neg_of_pos hn' h,mul_nonneg hn.le (b.side _ hx)]
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := hw
  exact he (line_zero a.ne (line _ hx) (line _ hy) (line _ hz))

theorem Tour.successor (t : Tour w) (he : (p,q) ∈ w) : ∃ r, (q,r) ∈ w := by
  obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp he
  have ht : Tour ((p,q)::(y++x)) := t.cycle
  have perm : (x++(p,q)::y).Perm ((p,q)::(y++x)) :=
    List.perm_middle.trans (.cons _ List.perm_append_comm)
  rw [tour_cons] at ht
  generalize y++x=l at ht perm
  cases l with
  | nil =>
    change q=p at ht
    exact ⟨q,perm.mem_iff.mpr (by simp [ht])⟩
  | cons e l =>
    have hp : q=e.1 := ht.1
    exact ⟨e.2,perm.mem_iff.mpr (by simp [hp])⟩

theorem Wide.follows (hw : Wide S) (t : Tour w) (sub : w ⊆ rim S)
    (ht : Route p v r) (hv : v ⊆ rim S) (he : (q,p) ∈ w) : v ⊆ w := by
  induction v generalizing p q with
  | nil => simp
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨hp,hb⟩ := ht
    change p=a at hp
    subst a
    obtain ⟨z,hz⟩ := t.successor he
    have eq := hw.unique (sub hz) (hv (List.mem_cons_self ..))
    subst z
    exact List.cons_subset.mpr ⟨hz,ih hb (List.cons_subset.mp hv).2 hz⟩

theorem Wide.cover (hw : Wide S) (t : Tour w) (sub : w ⊆ rim S) (hne : w ≠ [])
    (t' : Tour v) (hp : v.Perm (rim S)) : rim S ⊆ w := by
  obtain ⟨⟨p,q⟩,he⟩ := List.exists_mem_of_ne_nil w hne
  obtain ⟨s,l,eq⟩ := List.mem_iff_append.mp (hp.mem_iff.mpr (sub he))
  rw [eq] at hp t'
  have perm : ((p,q)::(l++s)).Perm (rim S) :=
    (List.perm_append_comm (l₁:=s) (l₂:=(p,q)::l)).symm.trans hp
  have hh : Tour ((p,q)::(l++s)) := t'.cycle
  exact fun _ h => List.cons_subset.mpr ⟨he,hw.follows t sub (tour_cons.mp hh)
    (List.cons_subset.mp perm.subset).2 he⟩ (perm.mem_iff.mpr h)

def localFee (x : ℂ) (e : Arc) := orient e.1 e.2 x / 2 + ‖vec e‖

theorem local_total (x : ℂ) (ht : Tour w) : (w.map (localFee x)).sum = total w := by
  obtain ⟨p,hp⟩ := ht
  suffices aux : ∀ (l : List Arc) (a b : ℂ), Route a l b →
      (l.map (localFee x)).sum = total l + (det b x - det a x)/2 by
    simpa using aux _ _ _ hp
  intro l
  induction l with
  | nil =>
    intro a b hab
    change a=b at hab
    simp [total,hab]
  | cons e l ih =>
    intro a b hab
    obtain ⟨ha,hl⟩ := hab
    rw [ha,List.map_cons,List.sum_cons,ih _ _ hl]
    simp only [total,fee,localFee,cross,orient,det,Complex.sub_re,Complex.sub_im,
      List.map_cons,List.sum_cons]
    ring

theorem Wide.upper (hw : Wide S) (hs : separated S) (hn : 2 ≤ S.card) (ht : Tour w)
    (sub : w ⊆ rim S) (hne : w ≠ []) : objective S ≤ total w + π := by
  obtain ⟨h,g⟩ := regular_exists S
  obtain ⟨_,c⟩ := panels_exist g hs
  obtain ⟨v,hp,_,t⟩ := sorted_walk g c hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨l,hl,hh⟩ := List.subperm_iff.mp ((rim_simple S).subperm (hw.cover ht sub hne t hp))
  have hv := local_total x t
  rw [(hp.map _).sum_eq,total,(hp.map _).sum_eq] at hv
  rw [total_rim,← local_total x ht,← (hl.map _).sum_eq,add_le_add_iff_right]
  unfold total; rw [← hv]
  apply (hh.map (localFee x)).sum_le_sum
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact add_nonneg (div_nonneg ((edge_data (sub (hl.mem_iff.mp he))).side _ hx)
    (by norm_num)) (norm_nonneg _)

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Coarse
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Outline (S : Finset ℂ) (x : ℂ) : List ℂ → ℂ → Prop
  | [], z => x=z ∧ x ∈ S
  | y::l, z => x ∈ S ∧ (∀ a ∈ S, 0 ≤ orient x y a) ∧ Outline S y l z

theorem Outline.first {l : List ℂ} (o : Outline S p l q) : p ∈ S := by
  cases l with
  | nil => exact o.2
  | cons => exact o.1

theorem Outline.expand {l : List ℂ} (o : Outline S p l q) :
    ∃ w : List Arc, Route p w q ∧ w ⊆ rim S ∧
      total w = shoelace p l/2 + perimeter (steps p l) := by
  induction l generalizing p with
  | nil => exact ⟨[],o.1,by simp,by simp [total,perimeter,steps,shoelace]⟩
  | cons y l ih =>
    obtain ⟨hp,hs,ho⟩ := o
    obtain ⟨u,hu,su,tu⟩ := elementary_chain hp ho.first hs
    obtain ⟨v,hv,sv,tv⟩ := ih ho
    refine ⟨u++v,(route_append ..).mpr ⟨y,hu,hv⟩,List.append_subset.mpr ⟨su,sv⟩,?_⟩
    rw [total_append,tu,tv]
    simp only [fee,cross,vec,shoelace,steps,perimeter,List.map_cons,List.sum_cons]
    ring

theorem Outline.wide {l : List ℂ} (o : Outline S p l p) (h : 0 < shoelace p l/2) :
    Wide S := by
  by_contra bad
  have hp := o.first
  have aux (xs : List ℂ) (x : ℂ) (a : Outline S x xs p) :
      shoelace x xs=det x p := by
    induction xs generalizing x with
    | nil =>
      rw [a.1]
      simp [shoelace,det,mul_comm]
    | cons y ys ih =>
      obtain ⟨hx,_,rest⟩ := a
      have hz : orient x y p=0 := by_contra fun hn => bad ⟨x,hx,y,rest.first,p,hp,hn⟩
      rw [shoelace,ih _ rest]
      simp only [orient,det,Complex.sub_im,Complex.sub_re] at hz ⊢
      linarith
  rw [aux _ _ o] at h
  simp [det,mul_comm] at h

theorem Outline.compare {l : List ℂ} (o : Outline S p l p) (h : 0 < shoelace p l/2)
    (hs : separated S) (hn : 2 ≤ S.card) :
    objective S ≤ shoelace p l/2 + perimeter (steps p l) + π := by
  obtain ⟨w,hw,sub,cost⟩ := o.expand
  have hne : w ≠ [] := by
    rintro rfl
    have hh : 0 ≤ perimeter (steps p l) := List.sum_nonneg (by
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact norm_nonneg _)
    simp only [total,List.map_nil,List.sum_nil] at cost
    linarith
  rw [← cost]
  exact (o.wide h).upper hs hn ⟨p,hw⟩ sub hne

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Hull
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! The Euclidean convex hull of every frame of lattice centers is the
intersection of the six corresponding axial closed half-planes. -/

theorem pt_mix (x y u v a b : ℝ) :
    a • pt x y + b • pt u v = pt (a*x+b*u) (a*y+b*v) := by
  apply Complex.ext <;> simp [pt] <;> ring

theorem between_mix {x y z : ℝ} (h : x ≤ y) (k : y ≤ z) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ a*x+b*z=y := by
  rcases (h.trans k).eq_or_lt with he|ht
  · exact ⟨1,0,by norm_num,by norm_num,by ring,by linarith⟩
  have hz := sub_pos.mpr ht
  refine ⟨(z-y)/(z-x),(y-x)/(z-x),div_nonneg (sub_nonneg.mpr k) hz.le,
    div_nonneg (sub_nonneg.mpr h) hz.le,?_,?_⟩ <;> field_simp <;> ring

theorem mix_vertical {S : Set ℂ} (h : Convex ℝ S) {x y z v : ℝ}
    (ha : pt v x ∈ S) (hb : pt v z ∈ S) (hy : x ≤ y) (hz : y ≤ z) : pt v y ∈ S := by
  obtain ⟨a,b,ha',hb',hs,he⟩ := between_mix hy hz
  have ht := h ha hb ha' hb' hs
  rw [pt_mix,he,← add_mul,hs,one_mul] at ht
  exact ht

theorem mix_horizontal {S : Set ℂ} (h : Convex ℝ S) {x y z v : ℝ}
    (ha : pt x v ∈ S) (hb : pt z v ∈ S) (hy : x ≤ y) (hz : y ≤ z) : pt y v ∈ S := by
  obtain ⟨a,b,ha',hb',hs,he⟩ := between_mix hy hz
  have ht := h ha hb ha' hb' hs
  rw [pt_mix,he,← add_mul,hs,one_mul] at ht
  exact ht

theorem mix_diagonal {S : Set ℂ} (h : Convex ℝ S) {x y z u v w : ℝ}
    (ha : pt x u ∈ S) (hb : pt z w ∈ S) (hy : x ≤ y) (hz : y ≤ z)
    (h1 : x+u=y+v) (h2 : z+w=y+v) : pt y v ∈ S := by
  obtain ⟨a,b,ha',hb',hs,he⟩ := between_mix hy hz
  have ht := h ha hb ha' hb' hs
  have hv : a*u+b*w=v := by
    linarith [congrArg (a * ·) h1,congrArg (b * ·) h2,congrArg (· * (y+v)) hs]
  rw [pt_mix,he,hv] at ht
  exact ht

namespace Frame
variable (f : Frame)

def start := pt 0 f.l
def rest := [pt f.l 0,pt f.p 0,pt f.p (f.q-f.h:ℝ),pt (f.p-f.h:ℝ) f.q,pt 0 f.q,f.start]
def corners : Set ℂ := {x | x ∈ f.rest}

def region : Set ℂ := {z | ∃ x y : ℝ, z=pt x y ∧
    0 ≤ x ∧ x ≤ f.p ∧ 0 ≤ y ∧ y ≤ f.q ∧ f.l ≤ x+y ∧ x+y+f.h ≤ (f.p:ℝ)+f.q}

theorem region_convex : Convex ℝ f.region := by
  rintro _ ⟨x,y,rfl,hx,hp,hy,hq,hl,hh⟩ _ ⟨u,v,rfl,hu,hr,hv,hs,ht,hw⟩ a b ha hb he
  refine ⟨_,_,pt_mix _ _ _ _ _ _,add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hu),?_,
    add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hv),?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hr hb,
      congrArg (· * (f.p:ℝ)) he]
  · linarith [mul_le_mul_of_nonneg_left hq ha,mul_le_mul_of_nonneg_left hs hb,
      congrArg (· * (f.q:ℝ)) he]
  · linarith [mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_left ht hb,
      congrArg (· * (f.l:ℝ)) he]
  linarith [mul_le_mul_of_nonneg_left hh ha,mul_le_mul_of_nonneg_left hw hb,
    congrArg (· * ((f.p:ℝ)+f.q-f.h)) he]

theorem centers_region : (↑f.centers : Set ℂ) ⊆ f.region := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨h1,h2,h3,h4⟩ := (f.membership _).mp ha
  exact ⟨a.1,a.2,rfl,by positivity,by exact_mod_cast h1,by positivity,by exact_mod_cast h2,
    by exact_mod_cast h3,by exact_mod_cast h4⟩

theorem corners_centers : f.corners ⊆ (↑f.centers : Set ℂ) := by
  have hl := f.lp
  have hm := f.lq
  have ht := f.hp
  have hr := f.hq
  intro z hz
  simp only [corners,Set.mem_ofPred_eq,rest,start,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Finset.mem_image.mpr ⟨(f.l,0),(f.membership _).mpr (by simp; omega),by simp [site]⟩
  · exact Finset.mem_image.mpr ⟨(f.p,0),(f.membership _).mpr (by simp; omega),by simp [site]⟩
  · exact Finset.mem_image.mpr ⟨(f.p,f.q-f.h),(f.membership _).mpr (by simp; omega),
      by simp [site,Nat.cast_sub hr]⟩
  · exact Finset.mem_image.mpr ⟨(f.p-f.h,f.q),(f.membership _).mpr (by simp; omega),
      by simp [site,Nat.cast_sub ht]⟩
  · exact Finset.mem_image.mpr ⟨(0,f.q),(f.membership _).mpr (by simp; omega),by simp [site]⟩
  exact Finset.mem_image.mpr ⟨(0,f.l),(f.membership _).mpr (by simp; omega),by simp [site]⟩

theorem region_inside : f.region ⊆ convexHull ℝ f.corners := by
  have H := convex_convexHull ℝ f.corners
  have c := subset_convexHull ℝ f.corners
  have h1 : pt 0 f.l ∈ convexHull ℝ f.corners := c (by simp [corners,rest,start])
  have h2 : pt f.l 0 ∈ convexHull ℝ f.corners := c (by simp [corners,rest])
  have h3 : pt f.p 0 ∈ convexHull ℝ f.corners := c (by simp [corners,rest])
  have h4 : pt f.p (f.q-f.h:ℝ) ∈ convexHull ℝ f.corners := c (by simp [corners,rest])
  have h5 : pt (f.p-f.h:ℝ) f.q ∈ convexHull ℝ f.corners := c (by simp [corners,rest])
  have h6 : pt 0 f.q ∈ convexHull ℝ f.corners := c (by simp [corners,rest])
  rintro _ ⟨x,y,rfl,hx,hp,hy,hq,hl,hh⟩
  have hl' : pt x (max 0 (f.l-x)) ∈ convexHull ℝ f.corners := by
    rcases le_total x (f.l:ℝ) with h|h
    · rw [max_eq_right (sub_nonneg.mpr h)]
      exact mix_diagonal H h1 h2 hx h (by ring) (by ring)
    rw [max_eq_left (sub_nonpos.mpr h)]
    exact mix_horizontal H h2 h3 h hp
  have hu' : pt x (min (f.q:ℝ) (f.p+f.q-f.h-x)) ∈ convexHull ℝ f.corners := by
    rcases le_total x (f.p-f.h:ℝ) with h|h
    · rw [min_eq_left (by linarith : (f.q:ℝ) ≤ f.p+f.q-f.h-x)]
      exact mix_horizontal H h6 h5 hx h
    rw [min_eq_right (by linarith : (f.p:ℝ)+f.q-f.h-x ≤ f.q)]
    exact mix_diagonal H h5 h4 h hp (by ring) (by ring)
  exact mix_vertical H hl' hu' (max_le hy (by linarith)) (le_min hq (by linarith))

theorem hull :
    convexHull ℝ (↑f.centers : Set ℂ)=f.region ∧ convexHull ℝ f.corners=f.region := by
  have h1 := convexHull_min f.centers_region f.region_convex
  have h2 := convexHull_mono (𝕜:=ℝ) f.corners_centers
  exact ⟨Set.Subset.antisymm h1 (f.region_inside.trans h2),
    Set.Subset.antisymm (h2.trans h1) f.region_inside⟩

end Frame

end GroemerDisks.Plane
end

-- GroemerDisks.FrameArea
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Exact boundary lengths and polygon areas. -/
namespace Frame
variable (f : Frame)

theorem perimeter_formula : perimeter (steps f.start f.rest) = 2*(f.stepsCount:ℝ) := by
  have length (x y u v r : ℝ) (hr : 0 ≤ r)
      (he : (x-u)^2+(x-u)*(y-v)+(y-v)^2=r^2) :
      ‖pt x y - pt u v‖=2*r := by
    have h := metric x y u v
    rw [dist_eq_norm,he] at h
    nlinarith [norm_nonneg (pt x y-pt u v)]
  have hl : (f.l:ℝ) ≤ f.p := by exact_mod_cast f.lp
  have hm : (f.l:ℝ) ≤ f.q := by exact_mod_cast f.lq
  have hh : (f.h:ℝ) ≤ f.q := by exact_mod_cast f.hq
  have hi : (f.h:ℝ) ≤ f.p := by exact_mod_cast f.hp
  simp only [perimeter,start,rest,steps,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,edge_count]
  rw [length _ _ _ _ (f.l:ℝ) (by positivity) (by ring),
      length _ _ _ _ (f.p-f.l:ℝ) (by linarith) (by ring),
      length _ _ _ _ (f.q-f.h:ℝ) (by linarith) (by ring),
      length _ _ _ _ (f.h:ℝ) (by positivity) (by ring),
      length _ _ _ _ (f.p-f.h:ℝ) (by linarith) (by ring),
      length _ _ _ _ (f.q-f.l:ℝ) (by linarith) (by ring)]
  ring

theorem area_formula : shoelace f.start f.rest/2 =
    (2*(f.p:ℝ)*f.q-(f.l:ℝ)^2-(f.h:ℝ)^2)*√3 := by
  simp only [shoelace,start,rest,det,pt]
  ring

theorem value : shoelace f.start f.rest/2 + perimeter (steps f.start f.rest)
    = candidate f.centers.card f.stepsCount := by
  have ht := f.count
  have he : 2*(f.lattice.card:ℝ) + f.l*((f.l:ℝ)+1)+f.h*((f.h:ℝ)+1)=
      2*((f.p:ℝ)+1)*((f.q:ℝ)+1) := by exact_mod_cast ht
  rw [f.area_formula,f.perimeter_formula,candidate,alpha,f.centers_card,f.edge_count]
  linarith [congrArg (· * √3) he]

theorem discriminant :
    ((f.stepsCount:ℤ)+3)^2+3 = 12*(f.centers.card:ℤ) +
      ((f.p+f.q:ℤ)-2*(f.l+f.h))^2+3*((f.p:ℤ)-f.q)^2+3*((f.l:ℤ)-f.h)^2 := by
  have ht : 2*(f.lattice.card:ℤ) + f.l*((f.l:ℤ)+1)+f.h*((f.h:ℤ)+1)=
      2*((f.p:ℤ)+1)*((f.q:ℤ)+1) := by exact_mod_cast f.count
  have hb : (f.stepsCount:ℤ)=2*((f.p:ℤ)+f.q)-(f.l+f.h:ℤ) := by
    unfold stepsCount
    rw [Nat.cast_sub (by have := f.lp; have := f.hq; omega)]
    push_cast
    ring
  rw [f.centers_card,hb]
  linarith

def realizes (n b : ℕ) : Prop :=
    f.centers.card=n ∧ separated f.centers ∧
    convexHull ℝ (↑f.centers : Set ℂ)=f.region ∧ convexHull ℝ f.corners=f.region ∧
    perimeter (steps f.start f.rest)=2*(b:ℝ) ∧
    shoelace f.start f.rest/2+perimeter (steps f.start f.rest)+π=candidate n b+π

theorem realizes_own : f.realizes f.centers.card f.stepsCount :=
  ⟨rfl,f.separation,f.hull.1,f.hull.2,f.perimeter_formula,congrArg (· + π) f.value⟩

theorem compare {n : ℕ} (hn : 2 ≤ n) (hf : f.realizes n (bestSteps n))
    (z : ℂ) (zs : List ℂ) (d : Drawing n (steps z zs)) :
    shoelace f.start f.rest / 2 + perimeter (steps f.start f.rest) + π ≤
      shoelace z zs / 2 + perimeter (steps z zs) + π ∧
    (shoelace z zs / 2 + perimeter (steps z zs) + π =
      shoelace f.start f.rest / 2 + perimeter (steps f.start f.rest) + π ↔
      d.optimal (bestSteps n)) := by
  rw [hf.2.2.2.2.2]
  exact coordinates hn z zs d
end Frame

end GroemerDisks.Plane
end

-- GroemerDisks.Inverse
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Inversion of the discriminant form, using rectangle coordinates.
Compare Kurz, Part II, Lemma 10.3. The representation itself is an input. -/
private theorem mod4 (x : ℤ) : (x%2=0 ∧ x^2%4=0) ∨ (x%2=1 ∧ x^2%4=1) := by
  rw [sq, Int.mul_emod]
  have h : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> omega

private theorem mod3 (x : ℤ) : (x%3=0 ∧ x^2%3=0) ∨ ((x%3=1 ∨ x%3=2) ∧ x^2%3=1) := by
  rw [sq,Int.mul_emod]
  have h : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> omega

theorem normalize_rep (B n x y z : ℤ) (h : B^2+6*B+12=12*n+form x y z) :
    ∃ a b c : ℤ, form x y z=form a b c ∧ (a+B)%3=0 ∧ a%2=b%2 ∧ B%2=c%2 := by
  have hm : (x+B)%3=0 ∨ (-x+B)%3=0 := by
    unfold form at h
    rcases mod3 B with h1|h1 <;> rcases mod3 x with h2|h2 <;> omega
  have hp : (x%2=y%2 ∧ B%2=z%2) ∨ (x%2=z%2 ∧ B%2=y%2) := by
    unfold form at h
    rcases mod4 B with h1|h1 <;> rcases mod4 x with h2|h2 <;>
      rcases mod4 y with h3|h3 <;> rcases mod4 z with h4|h4 <;> omega
  rcases hm with h1|h1 <;> rcases hp with h2|h2
  · exact ⟨x,y,z,rfl,h1,h2⟩
  · exact ⟨x,z,y,by unfold form; ring,h1,h2⟩
  · exact ⟨-x,y,z,by unfold form; ring,h1,by omega⟩
  exact ⟨-x,z,y,by unfold form; ring,h1,by omega⟩

private theorem small {B u : ℤ} (hb : 0 ≤ B) (h : u^2 ≤ B^2) : u ≤ B := by
  by_contra! hh
  nlinarith

theorem inverse_bounds (B x y z : ℤ) (hb : 0 ≤ B) (h : 7*form x y z ≤ B^2) :
    2*x+3*z ≤ B ∧ 2*x-3*z ≤ B ∧
    -x+3*y+3*z ≤ B ∧ -x+3*y-3*z ≤ B ∧ -x-3*y+3*z ≤ B ∧ -x-3*y-3*z ≤ B := by
  unfold form at h
  have aux (u v : ℤ) (he : u^2=y^2) (hf : v^2=z^2) :
      -x+3*u+3*v ≤ B := by
    apply small hb
    linarith [sq_nonneg (x+u),sq_nonneg (x+v),sq_nonneg (u-v)]
  refine ⟨small hb ?_,small hb ?_,aux y z rfl rfl,?_,?_,?_⟩
  · linarith [sq_nonneg (x-2*z),sq_nonneg y]
  · linarith [sq_nonneg (x+2*z),sq_nonneg y]
  · linarith [aux y (-z) rfl (by ring)]
  · linarith [aux (-y) z (by ring) rfl]
  linarith [aux (-y) (-z) (by ring) (by ring)]

theorem build_frame (B x y z : ℤ) (hb : 0 ≤ B) (hm : (x+B)%3=0)
    (hx : x%2=y%2) (hz : B%2=z%2) (h : 7*form x y z ≤ B^2) :
    ∃ f : Frame, (f.stepsCount:ℤ)=B ∧
      ((f.p+f.q:ℤ)-2*(f.l+f.h))=x ∧ (f.p:ℤ)-f.q=y ∧ (f.l:ℤ)-f.h=z := by
  have hs := inverse_bounds B x y z hb h
  let U := (2*B-x)/3
  let V := (B-2*x)/3
  have h1 : 3*U=2*B-x := by unfold U; omega
  have h2 : 3*V=B-2*x := by unfold V; omega
  let p := ((U+y)/2).toNat
  let q := ((U-y)/2).toNat
  let l := ((V+z)/2).toNat
  let t := ((V-z)/2).toNat
  have hp : 2*(p:ℤ)=U+y := by unfold p; omega
  have hq : 2*(q:ℤ)=U-y := by unfold q; omega
  have hl : 2*(l:ℤ)=V+z := by unfold l; omega
  have ht : 2*(t:ℤ)=V-z := by unfold t; omega
  refine ⟨⟨p,q,l,t,by omega,by omega,by omega,by omega⟩,?_⟩
  simp only [Frame.stepsCount]
  omega

theorem of_rep {n B : ℕ} {x y z : ℤ}
    (he : ((B:ℤ)+3)^2+3=12*n+form x y z)
    (hs : 7*form x y z ≤ (B:ℤ)^2) :
    ∃ f : Frame, f.realizes n B := by
  obtain ⟨a,b,c,h,h1,h2,h3⟩ := normalize_rep B n x y z (by linarith)
  rw [h] at he hs
  obtain ⟨f,hb,hx,hy,hz⟩ := build_frame B a b c (by positivity) h1 h2 h3 hs
  have hd := f.discriminant
  rw [hb,hx,hy,hz] at hd
  unfold form at he
  have hn : (f.centers.card:ℤ)=n := by linarith
  have ht := f.realizes_own
  rw [show f.centers.card=n by exact_mod_cast hn,show f.stepsCount=B by exact_mod_cast hb] at ht
  exact ⟨f,ht⟩

def firstFrame : Frame := ⟨12,13,10,3,by decide,by decide,by decide,by decide⟩

theorem first_count : firstFrame.centers.card=121 ∧ firstFrame.stepsCount=37 := by
  have h := firstFrame.count
  rw [firstFrame.centers_card]
  have ha : firstFrame.p=12 := rfl
  have hb : firstFrame.q=13 := rfl
  have hc : firstFrame.l=10 := rfl
  have hd : firstFrame.h=3 := rfl
  rw [ha,hb,hc,hd] at h
  exact ⟨by omega,rfl⟩

theorem first_realized : firstFrame.realizes 121 37 := by
  have ht := firstFrame.realizes_own
  rwa [first_count.1,first_count.2] at ht

theorem first_value : shoelace firstFrame.start firstFrame.rest/2 +
    perimeter (steps firstFrame.start firstFrame.rest)+π=74+203*√3+π := by
  rw [first_realized.2.2.2.2.2]
  norm_num [candidate,alpha]
  ring

theorem first_optimum (z : ℂ) (zs : List ℂ) (d : Drawing 121 (steps z zs)) :
    firstFrame.centers.card=121 ∧ separated firstFrame.centers ∧
    convexHull ℝ (↑firstFrame.centers : Set ℂ)=firstFrame.region ∧
    convexHull ℝ firstFrame.corners=firstFrame.region ∧
    shoelace firstFrame.start firstFrame.rest/2 +
      perimeter (steps firstFrame.start firstFrame.rest)+π=74+203*√3+π ∧
    74+203*√3+π ≤ shoelace z zs/2+perimeter (steps z zs)+π ∧
    (shoelace z zs/2+perimeter (steps z zs)+π=74+203*√3+π ↔ d.optimal 37) :=
  ⟨first_count.1,firstFrame.separation,firstFrame.hull.1,firstFrame.hull.2,
    first_value,coordinates_121 z zs d⟩

def gapFrame : Frame := ⟨7,9,7,6,by decide,by decide,by decide,by decide⟩

theorem gap_realized : gapFrame.realizes 31 19 := by
  have h := gapFrame.count
  have hp : gapFrame.p=7 := rfl
  have hq : gapFrame.q=9 := rfl
  have hl : gapFrame.l=7 := rfl
  have hh : gapFrame.h=6 := rfl
  rw [hp,hq,hl,hh] at h
  have ht := gapFrame.realizes_own
  rwa [gapFrame.centers_card,show gapFrame.lattice.card=31 by omega,
    show gapFrame.stepsCount=19 by rfl] at ht

theorem missing_step_31 (f : Frame) (h : f.centers.card=31) : f.stepsCount ≠ 18 := by
  intro hb
  have he := f.discriminant
  rw [h,hb] at he
  apply no_form ((f.p+f.q:ℤ)-2*(f.l+f.h)) ((f.p:ℤ)-f.q) ((f.l:ℤ)-f.h) 2 1
  unfold form
  norm_num at he ⊢
  linarith

end GroemerDisks.Plane
end

-- GroemerDisks.Attainment
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

/-- The six directed sides support the actual finite set of lattice sites,
including the cases of zero length sides. -/
theorem frame_outline (f : Frame) : Outline f.centers f.start f.rest f.start := by
  have hl : (f.l:ℝ) ≤ f.p := by exact_mod_cast f.lp
  have hm : (f.l:ℝ) ≤ f.q := by exact_mod_cast f.lq
  have hh : (f.h:ℝ) ≤ f.q := by exact_mod_cast f.hq
  have hi : (f.h:ℝ) ≤ f.p := by exact_mod_cast f.hp
  have inS (x : ℂ) (h : x ∈ f.rest) : x ∈ f.centers := f.corners_centers h
  simp only [Frame.rest,Outline]
  refine ⟨inS _ (by simp [Frame.rest]),?_,inS _ (by simp [Frame.rest]),?_,
    inS _ (by simp [Frame.rest]),?_,inS _ (by simp [Frame.rest]),?_,
    inS _ (by simp [Frame.rest]),?_,inS _ (by simp [Frame.rest]),?_,True.intro,
    inS _ (by simp [Frame.rest])⟩
  all_goals
    intro z hz
    obtain ⟨x,y,rfl,x0,xp,y0,yq,cl,ch⟩ := f.centers_region hz
    simp only [Frame.start,orient,det,pt,Complex.sub_re,Complex.sub_im]
  · convert mul_nonneg (show 0 ≤ 2*√3*f.l by positivity) (sub_nonneg.mpr cl) using 1
    ring
  · convert mul_nonneg (mul_nonneg (show 0 ≤ 2*√3 by positivity) (sub_nonneg.mpr hl)) y0 using 1
    ring
  · convert mul_nonneg (mul_nonneg (show 0 ≤ 2*√3 by positivity) (sub_nonneg.mpr hh))
      (sub_nonneg.mpr xp) using 1
    ring
  · convert mul_nonneg (show 0 ≤ 2*√3*f.h by positivity) (sub_nonneg.mpr ch) using 1
    ring
  · convert mul_nonneg (mul_nonneg (show 0 ≤ 2*√3 by positivity) (sub_nonneg.mpr hi))
      (sub_nonneg.mpr yq) using 1
    ring
  · convert mul_nonneg (mul_nonneg (show 0 ≤ 2*√3 by positivity) (sub_nonneg.mpr hm)) x0 using 1
    ring

theorem frame_upper (f : Frame) (hn : 2 ≤ f.centers.card)
    (ha : f.stepsCount+2 < 2*f.centers.card) :
    objective f.centers ≤ candidate f.centers.card f.stepsCount+π := by
  have hv := f.value
  have hm : (f.stepsCount:ℝ)+2 < 2*(f.centers.card:ℝ) := by exact_mod_cast ha
  have hp : 0 < shoelace f.start f.rest/2 := by
    rw [f.perimeter_formula,candidate,alpha] at hv
    linarith [mul_lt_mul_of_pos_right hm (show 0 < √3 by positivity)]
  rw [← hv]
  exact (frame_outline f).compare hp f.separation hn

theorem frame_optimal (f : Frame) (hn : 2 ≤ f.centers.card)
    (ha : f.stepsCount+2 < 2*f.centers.card)
    (hk : f.stepsCount = bestSteps f.centers.card) :
    objective f.centers = candidate f.centers.card f.stepsCount+π ∧
    UnitMesh f.centers f.stepsCount ∧
    ∀ T : Finset ℂ, separated T → T.card = f.centers.card → objective f.centers ≤ objective T := by
  have hu := frame_upper f hn ha
  have hd := all_sites f.separation hn
  rw [Claim,← hk] at hd
  have eq := le_antisymm hu hd.1
  refine ⟨eq,hd.2.mp eq,?_⟩
  intro T ht nt
  have hh := (all_sites ht (show 2 ≤ T.card by omega)).1
  rw [nt,← hk] at hh
  exact hu.trans hh

/-- Attainment and optimality in the same finite-set objective.
No drawing, area, arithmetic or triangulation input is required. -/
theorem minimum_121 :
    firstFrame.centers.card=121 ∧ separated firstFrame.centers ∧
    objective firstFrame.centers=74+203*√3+π ∧ UnitMesh firstFrame.centers 37 ∧
    ∀ T : Finset ℂ, separated T → T.card=121 →
      objective firstFrame.centers ≤ objective T ∧
      (objective T=objective firstFrame.centers ↔ UnitMesh T 37) := by
  obtain ⟨hn,hk⟩ := first_count
  obtain ⟨hv,hu,_⟩ := frame_optimal firstFrame (by omega) (by omega)
    (by rw [hn,hk,steps_121])
  rw [hn,hk,first_value] at hv
  rw [hk] at hu
  refine ⟨hn,firstFrame.separation,hv,hu,?_⟩
  intro T ht nt
  rw [hv]
  exact all_121 T ht nt

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Envelope
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {x a b c : ℂ}

def loss (h : Height) (p q r x : ℂ) : ℝ := gap h p q r x / orient p q r

theorem Cell.loss_eq (f : Cell S h p q r) {u : ℂ} (hq : slack h p u q=0)
    (hr : slack h p u r=0) (x : ℂ) :
    loss h p q r x = slack h p u x := by
  rw [loss,gap_slack _ _ _ _ _ u,hq,hr,mul_zero,mul_zero,sub_zero,sub_zero]
  exact (div_eq_iff f.pos.ne').mpr (mul_comm _ _)

theorem Cell.loss_cycle (f : Cell S h p q r) (x : ℂ) :
    loss h q r p x = loss h p q r x := by
  obtain ⟨u,_,hq,hr⟩ := f.witness
  rw [f.loss_eq hq hr,f.cycle.loss_eq (u:=u)
    (by rw [slack_move h p q,hr,hq,sub_zero])
    (by rw [slack_move h p q,slack_self,hq,sub_zero]),slack_move h p q,hq,sub_zero]

theorem Cell.above (f : Cell S h p q r) (hx : x ∈ S) :
    0 ≤ loss h p q r x := div_nonneg (f.gap_nonneg hx) f.pos.le

theorem Cell.contact (g : Regular S h) (f : Cell S h p q r) (hx : x ∈ S)
    (e : loss h p q r x=0) : x=p ∨ x=q ∨ x=r := by
  rw [loss,div_eq_iff f.pos.ne',zero_mul] at e
  by_contra! he
  exact g.generic _ f.first _ f.second _ f.third _ hx f.pos he.1 he.2.1 he.2.2 e

theorem Cell.bary (f : Cell S h p q r) (d : Cell S h a b c) (x : ℂ) :
    orient p q r * (loss h a b c x - loss h p q r x) =
      orient q r x * loss h a b c p + orient r p x * loss h a b c q +
      orient p q x * loss h a b c r := by
  obtain ⟨u,_,hq,hr⟩ := d.witness
  have ht : orient q r x + orient r p x + orient p q x = orient p q r := by
    simp only [orient,det,Complex.sub_re,Complex.sub_im]; ring
  have h1 : orient p x r = orient r p x := (rotate r p x)
  rw [mul_sub,show orient p q r * loss h p q r x = gap h p q r x by
    rw [loss,mul_div_cancel₀ _ f.pos.ne'],gap_slack _ _ _ _ _ u,h1]
  simp only [d.loss_eq hq hr,slack_move h a p]
  linarith only [congrArg (· * slack h a u p) ht]

theorem hull_left (h0 : ∀ y ∈ S, orient p q y ≤ 0)
    (hx : x ∈ convexHull ℝ (↑S : Set ℂ)) : orient p q x ≤ 0 := by
  refine (convexHull_min (t:={z | orient p q z ≤ 0}) (fun y hy => h0 y hy) ?_) hx
  intro y hy z hz u v hu hv hs
  change orient p q y ≤ 0 at hy
  change orient p q z ≤ 0 at hz
  change orient p q (u • y + v • z) ≤ 0
  have he : orient p q (u • y + v • z) = u*orient p q y + v*orient p q z := by
    simp [orient,det]
    rw [show v = 1-u by linarith]
    ring
  exact he.le.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hy)
    (mul_nonpos_of_nonneg_of_nonpos hv hz))

theorem Cell.across (g : Regular S h) (f : Cell S h p q r)
    (hx : x ∈ convexHull ℝ (↑S : Set ℂ)) (hn : orient p q x < 0) :
    ∃ y, Cell S h q p y ∧ loss h q p y x < loss h p q r x := by
  have hd : ∃ y, Cell S h q p y := by
    by_contra h'
    have := hull_left (f.edge.symm.boundary.mp h') hx
    rw [reverse] at this
    linarith
  obtain ⟨y,d⟩ := hd
  obtain ⟨u,_,hp,hy⟩ := d.witness
  have hr : 0 < loss h q p y r := by
    refine lt_of_le_of_ne (d.above f.third) ?_
    intro hh
    rcases d.contact g f.third hh.symm with e|e|e
    · exact f.cycle.edge.ne e.symm
    · exact f.cycle.cycle.edge.ne e
    have := d.pos
    rw [← e,reverse] at this
    linarith [f.pos]
  have hh := f.bary d x
  rw [d.loss_eq hp hy p,d.loss_eq hp hy q,hp,slack_self,mul_zero,mul_zero,zero_add,zero_add] at hh
  refine ⟨y,d,?_⟩
  exact sub_neg.mp (neg_of_mul_neg_right (hh.trans_lt (mul_neg_of_neg_of_pos hn hr)) f.pos.le)

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Tiles
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {x a b c : ℂ}
def corners3 (p q r : ℂ) : Set ℂ := {p,q,r}

def covers (p q r x : ℂ) : Prop :=
  0 ≤ orient p q x ∧ 0 ≤ orient q r x ∧ 0 ≤ orient r p x

theorem covers.cycle (hx : covers p q r x) : covers q r p x := ⟨hx.2.1,hx.2.2,hx.1⟩

theorem covers.of_hull (f : Cell S h p q r) (hx : x ∈ convexHull ℝ (corners3 p q r)) :
    covers p q r x := by
  have ht (a b : ℂ) (h1 : 0 ≤ orient a b p) (h2 : 0 ≤ orient a b q) (h3 : 0 ≤ orient a b r) :
      0 ≤ orient a b x := by
    have hu : x ∈ convexHull ℝ (↑({p,q,r} : Finset ℂ) : Set ℂ) := by simpa [corners3] using hx
    have hl := hull_left (p:=b) (q:=a) (fun y hy => by
      rw [reverse]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl <;> linarith) hu
    rw [reverse] at hl
    linarith
  have h1 (y z : ℂ) : 0 ≤ orient y z y := by simp [orient,det]
  have h2 (y z : ℂ) : 0 ≤ orient y z z := by simp [orient,det,mul_comm]
  exact ⟨ht p q (h1 _ _) (h2 _ _) f.pos.le,
    ht q r (by rw [rotate];exact f.pos.le) (h1 _ _) (h2 _ _),
    ht r p (h2 _ _) (by rw [rotate,rotate];exact f.pos.le) (h1 _ _)⟩

theorem mix_three {U : Set ℂ} {u v w : ℝ} (h1 : 0 ≤ u) (h2 : 0 ≤ v)
    (h3 : 0 ≤ w) (hs : u+v+w=1)
    (hp : 0 < u → p ∈ U) (hq : 0 < v → q ∈ U) (hr : 0 < w → r ∈ U) :
    u • p + v • q + w • r ∈ convexHull ℝ U := by
  have h0 : U.Nonempty := by
    rcases lt_or_ge 0 u with hu|hu
    · exact ⟨p,hp hu⟩
    rcases lt_or_ge 0 v with hv|hv
    · exact ⟨q,hq hv⟩
    exact ⟨r,hr (by linarith)⟩
  have fix (t : ℝ) (z : ℂ) (ht : 0 ≤ t) (hz : 0 < t → z ∈ U) :
      ∃ y ∈ U, t • z = t • y := by
    rcases ht.eq_or_lt with e|e
    · obtain ⟨y,hy⟩ := h0
      exact ⟨y,hy,by simp [← e]⟩
    exact ⟨z,hz e,rfl⟩
  obtain ⟨i,hi,ei⟩ := fix u p h1 hp
  obtain ⟨j,hj,ej⟩ := fix v q h2 hq
  obtain ⟨k,hk,ek⟩ := fix w r h3 hr
  rw [ei,ej,ek]
  have he := (convex_convexHull ℝ U).sum_mem (t:=Finset.univ)
    (w:=![u,v,w]) (z:=![i,j,k]) (by
      intro d _
      fin_cases d
      · exact h1
      · exact h2
      exact h3) (by simpa [Fin.sum_univ_succ,add_assoc] using hs)
    (by
      intro d _
      apply subset_convexHull
      fin_cases d
      · exact hi
      · exact hj
      exact hk)
  simpa [Fin.sum_univ_succ,add_assoc] using he

theorem covers.convex {U : Set ℂ} (f : Cell S h p q r) (hx : covers p q r x)
    (hp : 0 < orient q r x → p ∈ U) (hq : 0 < orient r p x → q ∈ U)
    (hr : 0 < orient p q x → r ∈ U) : x ∈ convexHull ℝ U := by
  have hz := f.pos
  have ht : orient q r x + orient r p x + orient p q x = orient p q r := by
    simp only [orient,det,Complex.sub_re,Complex.sub_im]; ring
  have hm := mix_three (div_nonneg hx.2.1 hz.le) (div_nonneg hx.2.2 hz.le)
    (div_nonneg hx.1 hz.le) (by rw [← add_div,← add_div,ht,div_self hz.ne'])
    (fun t => hp ((div_pos_iff_of_pos_right hz).mp t))
    (fun t => hq ((div_pos_iff_of_pos_right hz).mp t))
    (fun t => hr ((div_pos_iff_of_pos_right hz).mp t))
  convert hm using 1
  apply Complex.ext <;> simp <;> field_simp <;>
    simp only [orient,det,Complex.sub_re,Complex.sub_im] <;> ring

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Tiling
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {x a b c : ℂ}

theorem Cell.front (f : Cell S h p q r) (d : Cell S h a b c) (hx : covers p q r x) :
    loss h p q r x ≤ loss h a b c x := by
  have ht : 0 ≤ orient p q r * (loss h a b c x - loss h p q r x) := by
    rw [f.bary d]
    exact add_nonneg (add_nonneg (mul_nonneg hx.2.1 (d.above f.first))
      (mul_nonneg hx.2.2 (d.above f.second))) (mul_nonneg hx.1 (d.above f.third))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht f.pos)

theorem Cell.share (g : Regular S h) (f : Cell S h p q r) (d : Cell S h a b c)
    (hx : covers p q r x) (hy : covers a b c x) (ht : 0 < orient q r x) :
    p ∈ corners3 a b c := by
  have hb := f.bary d x
  rw [le_antisymm (d.front f hy) (f.front d hx),sub_self,mul_zero] at hb
  apply d.contact g f.first
  by_contra ne
  have hp := mul_pos ht ((d.above f.first).lt_of_ne (Ne.symm ne))
  linarith [mul_nonneg hx.2.2 (d.above f.second),mul_nonneg hx.1 (d.above f.third)]

theorem Cell.intersection (g : Regular S h) (f : Cell S h p q r) (d : Cell S h a b c) :
    convexHull ℝ (corners3 p q r) ∩ convexHull ℝ (corners3 a b c) =
      convexHull ℝ (corners3 p q r ∩ corners3 a b c) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hx,hy⟩
  have hw := covers.of_hull f hx
  have hv := covers.of_hull d hy
  exact hw.convex f (fun t => ⟨by simp [corners3],f.share g d hw hv t⟩)
    (fun t => ⟨by simp [corners3],f.cycle.share g d hw.cycle hv t⟩)
    (fun t => ⟨by simp [corners3],f.cycle.cycle.share g d hw.cycle.cycle hv t⟩)

theorem Cell.no_extra (g : Regular S h) (f : Cell S h p q r) (hx : x ∈ S)
    (hy : x ∈ convexHull ℝ (corners3 p q r)) : x ∈ corners3 p q r := by
  have hz := covers.of_hull f hy
  have ht : orient q r x + orient r p x + orient p q x = orient p q r := by
    simp only [orient,det,Complex.sub_re,Complex.sub_im]; ring
  have hn (y : ℂ) (hh : y ∈ S) : 0 ≤ slack h x x y := by
    rcases eq_or_ne y x with rfl|e
    · simp
    exact (g.strict x hx y hh e).le
  apply f.contact g hx
  apply le_antisymm _ (f.above hx)
  apply div_nonpos_of_nonpos_of_nonneg _ f.pos.le
  rw [gap_slack _ _ _ _ _ x,show orient p x r = orient r p x from rotate _ _ _]
  simp only [slack_move h x p,slack_self]
  linarith only [congrArg (· * slack h x x p) ht,mul_nonneg hz.2.1 (hn _ f.first),
    mul_nonneg hz.2.2 (hn _ f.second),mul_nonneg hz.1 (hn _ f.third)]

theorem cell_cover (g : Regular S h) (f : Cell S h p q r)
    (hx : x ∈ convexHull ℝ (↑S : Set ℂ)) :
    ∃ a b c, Cell S h a b c ∧ x ∈ convexHull ℝ (corners3 a b c) := by
  let W := (S ×ˢ S ×ˢ S).filter (fun e => Cell S h e.1 e.2.1 e.2.2)
  have mem {u v z : ℂ} (d : Cell S h u v z) : (u,v,z) ∈ W :=
    mem_filter.mpr ⟨mem_product.mpr ⟨d.first,mem_product.mpr ⟨d.second,d.third⟩⟩,d⟩
  obtain ⟨⟨a,b,c⟩,ha,hmin⟩ := W.exists_min_image
    (fun e => loss h e.1 e.2.1 e.2.2 x) ⟨_,mem f⟩
  have d : Cell S h a b c := (mem_filter.mp ha).2
  have hl {u v z : ℂ} (j : Cell S h u v z) (he : loss h u v z x = loss h a b c x) :
      0 ≤ orient u v x := by
    by_contra! h0
    obtain ⟨y,i,hi⟩ := j.across g hx h0
    rw [he] at hi
    exact hi.not_ge (hmin (v,u,y) (mem i))
  have cov : covers a b c x := ⟨hl d rfl,hl d.cycle (d.loss_cycle x),
    hl d.cycle.cycle ((d.cycle.loss_cycle x).trans (d.loss_cycle x))⟩
  exact ⟨a,b,c,d,cov.convex d (by simp [corners3]) (by simp [corners3]) (by simp [corners3])⟩

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Groemer
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

/-- A geometric tiling of the actual convex hull. The index relation may
include cyclic permutations, which describe the very same closed set. -/
def Tiled (S : Finset ℂ) : Prop :=
  ∃ T : ℂ → ℂ → ℂ → Prop,
    (∀ p q r, T p q r → 0 < orient p q r ∧ dist p q = 2 ∧ dist q r = 2 ∧ dist r p = 2) ∧
    (∀ x, x ∈ S ↔ ∃ p q r, T p q r ∧ x ∈ corners3 p q r) ∧
    (∀ x, x ∈ convexHull ℝ (↑S : Set ℂ) ↔ ∃ p q r, T p q r ∧
      x ∈ convexHull ℝ (corners3 p q r)) ∧
    (∀ p q r a b c, T p q r → T a b c →
      convexHull ℝ (corners3 p q r) ∩ convexHull ℝ (corners3 a b c) =
        convexHull ℝ (corners3 p q r ∩ corners3 a b c))

theorem Cell.subset (f : Cell S h p q r) : corners3 p q r ⊆ (↑S : Set ℂ) := by
  intro x hx
  rcases hx with e|e|e
  · exact e.symm ▸ f.first
  · exact e.symm ▸ f.second
  · exact (show x=r from e).symm ▸ f.third

theorem unit_edge {k : ℕ} (c : Complete ts) (i : Ideal ts k) (f : Cell S h p q r) :
    dist p q = 2 := by
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp (c.cover f)
  have ht := i.2.2 a ha
  rw [unitTriangle,a.ueq,a.veq,a.weq] at ht
  rw [dist_comm,dist_eq_norm]
  simp only [Panel.arcs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2

theorem UnitMesh.tiles {k : ℕ} (hm : UnitMesh S k) (hl : k+2 < 2*S.card) :
    Tiled S := by
  obtain ⟨h,ts,g,c,i⟩ := hm
  have he := c.euler g (Finset.card_pos.mp (by omega))
  rw [i.1] at he
  obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos (show 0 < ts.length by omega)
  refine ⟨Cell S h,fun p q r f => ⟨f.pos,unit_edge c i f,unit_edge c i f.cycle,
    unit_edge c i f.cycle.cycle⟩,?_,?_,fun _ _ _ _ _ _ f d => f.intersection g d⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨a,b,c,d,hx'⟩ := cell_cover g t.cell (subset_convexHull ℝ (↑S : Set ℂ) hx)
      exact ⟨a,b,c,d,d.no_extra g hx hx'⟩
    rintro ⟨p,q,r,f,hx⟩
    exact f.subset hx
  intro x
  refine ⟨cell_cover g t.cell,?_⟩
  rintro ⟨p,q,r,f,hx⟩
  exact convexHull_mono f.subset hx

theorem step_room {n : ℕ} (hn : 3 ≤ n) : bestSteps n+2 < 2*n := by
  rcases hn.eq_or_lt with e|e
  · have := (small_steps (n:=n) (by omega) (by omega)).1
    omega
  have hi : threshold n ≤ n := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show n+3 ≤ threshold n+2 by omega) 2
    have hl := (threshold_bounds (n:=n) (by omega)).1
    have hr : 12*n ≤ (n+3)^2+3 := by
      have hf : 6*n ≤ n^2+9 := by
        have ht : 6*(n:ℤ) ≤ (n:ℤ)^2+9 := by nlinarith [sq_nonneg ((n:ℤ)-3)]
        exact_mod_cast ht
      nlinarith
    omega
  unfold bestSteps
  split <;> omega

/-- Every configuration attaining the proposed area, or doing better,
must tile its convex hull by equilateral triangles of side two. -/
theorem geometric_rigidity (hs : separated S) (hn : 3 ≤ S.card)
    (hv : objective S ≤ candidate S.card (bestSteps S.card)+π) :
    objective S = candidate S.card (bestSteps S.card)+π ∧
    hullLength S = 2*(bestSteps S.card:ℝ) ∧ Tiled S := by
  obtain ⟨he,hiff⟩ := all_sites hs (by omega)
  have hh := le_antisymm hv he
  have hm := hiff.mp hh
  refine ⟨hh,?_,hm.tiles (step_room hn)⟩
  obtain ⟨_,_,_,_,hi⟩ := hm
  exact hi.2.1

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Witnesses
namespace GroemerDisks.Plane.Net.Arithmetic

-- Rebuild with checks/generate.py. The kernel checks all digits in Tables.lean.
def seedData : List ℕ := [4368, 4352, 4624, 4608, 8721, 8720, 8704, 8977, 8976, 13089, 9233, 13073, 13072, 13345, 13344, 13329, 17442, 13601, 17441, 13585, 17425, 17698, 21825, 17697, 21810, 17681, 17954, 21794, 17953, 21793, 22066, 18210, 22065, 22050, 26163, 22049, 22322, 26162, 22321, 22306, 26146, 26419, 22578, 30546, 26418, 30531, 26417, 26402, 26675, 30515, 30529, 26674, 30514, 30787, 26658, 26931, 30786, 30771, 34884, 31058, 30770, 31043, 34883, 30754, 31042, 31027, 34867, 35140, 31026, 31299, 39267, 35139, 39252, 31283, 35138, 35123, 35396, 39236, 35122, 39250, 35395, 39235, 39508, 35394, 35379, 35652, 39507, 39492]

def blocks : List ℕ := [
  0x7f8001fc20402102000003f810a10002120007f04141030618000fe08281041400001fc1040a0c2030003f810a08000120007f02140810a00000fe0c201061000001fc0040a000ff0003f830610104060007f02102010618000fe08202060c18001fc10402082000003f830608004060007f060c0830600000fe04201021000001fc00402002000003f810610001fe0007f040c1010218000fe08181040c00001fc0020a001830003f810608102060007f020c0810600000fe00181000c00001fc10202081000003f810210002060007f020810003fc000fe04101020800001fc00202001000003f810208000060007f02040810200000fe00081000400001fc0000200000,
  0x81c1030630000fe10381081c00001fc00802004000003f830e10006120007f0a181050a18000fe143010a1800001fc2060a000ff0003f830e08204120007f061c0830e00000fe10304061830001fc1060e083830003f850a10206060007f041c10005fc000fe08381041c00001fc20602103000003f850a08001fe0007f0a140850a00000fe00381001c00001fc1060a0c3030003f810a20104120007f06181030a18000fe0c301061800001fc0060a102830003f810628106060007f081410003fc000fe10281081400001fc10602083000003f830a10006060007f02181010a18000fe04301021800001fc00602003000003f830a08204060007f06140830a00000fe10202,
  0x3f870e08306120007f0e1c0870e00000fe10481082400001fc2080e000ff0003f831210108120007f0a202011218000fe18385062418001fc20616144030003f831208008120007f06240831200000fe144010a2000001fc2080a183830003f811210001fe0007f0c1c1050e18000fe183810c1c00001fc1080e004830003f811208208060007f02240811200000fe00481002400001fc20802104000003f850e10206120007f062020003fc000fe183040a1c18001fc1080a0c4030003f850e08306060007f0a1c0850e00000fe0c401062000001fc30602183000003f850a20108060007f081c2030e18000fe084020007f8001fc10802084000003f830a28008060007f,
  0xe2418001fc20a0e000ff0003f871208408060007f0e240871200000fe204020c2430001fc40802204000003f811610308120007f0a281030648000fe145010a2800001fc20a0a005830003f811608001fe0007f022c0811600000fe00581002c00001fc10a0e184830003f870e2020a060007f0c241051218000fe184810c2400001fc20a02105000003f8112281061e0007f0e2010003fc000fe1c4010e2000001fc10a0a0c5030003f8512100061e0007f06281070e18000fe0c501062800001fc3080a004890003f85120810a060007f0a240851200000fe085020007f8001fc10a02085000003f870e10308060007f02281031218000fe04501022800001fc3080218400,
  0x10244030e48000fe20502122418001fc40a02205000003f89120820c060007f12240891200000fe106020e2830001fc20c02106000003f850e40001fe0007f0c2c1051618000fe185810c2c00001fc10c0a0c6030003f811628408120007f06301051230000fe0c601063000001fc00c0a1c5030003f85161010c060007f0e2810003fc000fe1c5010e2800001fc10c02086000003f85160800c060007f0a2c0851600000fe20481102400001fc00c02006000003f81162020a120007f082c2071218000fe185040007f8001fc30816105830003f85122830a060007f082c1031230000fe10581082c00001fc30a02185000003f871210002fe0007f0e204011618000fe20404,
  0x3f851a1000e060007f02381031248000fe04701023800001fc00e02007000003f851a08001fe0007f0a340851a00000fe1c6010e3000001fc30a1a186060003f87162040a120007f102c2031a18000fe24505122448001fc30c0a205830003f81163820c120007f102c10003fc000fe20581102c00001fc00c16245030003f831a1030c060007f12281071618000fe24501122800001fc30c02186000003f831a0810a1e0007f06340831a00000fe146050007f8001fc20c0e086830003f87161010c120007f04341091218000fe08681043400001fc40a0a146030003f87160800c120007f0e2c0871600000fe146010a3000001fc20c0a000ff0003f89121040a060007f,
  0x103400001fc30e02187000003f811e10001fe0007f043c1071a18000fe08781043c00001fc20e0e246030003f811e0850a120007f023c0811e00000fe24601123000001fc40c0e285830003f871a1000e120007f142c10003fc000fe28581142c00001fc20e0a206060003f871a0800c1e0007f0e340871a00000fe107040c3430001fc40c0a0017f0003f851a2020e060007f0e304091618000fe107020007f8001fc20e02107000003f831a2840c060007f0c342091230000fe20602023830001fc40c02206000003f89161030c120007f0c341051a18000fe186810c3400001fc00e0a000ff0003f89160850a060007f122c0891600000fe28502063060001fc50a0228500,
  0x16301071a30000fe2c601163000001fc0100a187830003f8b162040e060007f0c3c1091a18000fe187810c3c00001fc40e02207000003f811e28010060007f024010003fc000fe04801024000001fc01002008000003f891a1030c1e0007f103440b1618000fe1c705123418001fc50c0a246090003f891a0810a2a0007f12340891a00000fe286040007f8001fc30e0e1c7030003f8b161050c060007f0e381031e18000fe1c7010e3800001fc50c02286000003f8b1608000360007f162c08b1600000fe10781083c00001fc30e0a000ff0003f831e1020e120007f10342011e18000fe18704063c18001fc00e16206830003f831e0830e060007f063c0831e00000fe20681,
  0x3f83220850e060007f06440832200000fe28702000bf8001fc50e02287000003f8b1a10310060007f044410003fc000fe08881044400001fc31002188000003f8b1a0860c060007f163408b1a00000fe20781103c00001fc60c02306000003f89164040e120007f0a402071e18000fe247050007f8001fc50c16148030003f891a28010120007f0a401031e30000fe148010a4000001fc2100a247030003f871e10006360007f12381071648000fe24701123800001fc40e0e000ff0003f871e08210060007f0e3c0871e00000fe108020c3c30001fc21002108000003f891a2050c120007f14341091248000fe28681143400001fc40e0a2c6030003f831e28001fe0007f,
  0x64800001fc0120a208060003f832228112060007f143c20003fc000fe08902163830001fc11202089000003f891e20012060007f143c1052218000fe28781143c00001fc01202009000003f8b1a28410060007f16382071e30000fe208020007f8001fc41002208000003f852210310120007f16381091e18000fe2c701163800001fc40e1a306830003f85220860c120007f0a440852200000fe30681183400001fc50e0e000ff0003f891e1040a2a0007f0e402032218000fe08887123c18001fc3100e1c8030003f891e0830e1e0007f123c0891e00000fe1c8010e4000001fc50e0a188060003f832210001fe0007f0a4040b1a18000fe28704064418001fc3100a30606,
  0x1a3810003fc000fe347011a3800001fc5100a009830003f812608312060007f024c0812600000fe00981004c00001fc31202189000003f8d1a20510060007f104420b1e18000fe288020007f8001fc51002288000003f8b1a38112120007f10441091e30000fe20881104400001fc50e1a149030003f8b1e10012120007f0a4810d1a18000fe149010a4800001fc60e0a000ff0003f8b1e08410120007f163c08b1e00000fe30704064830001fc1120e2c7090003f8d1a1060e060007f12402031e48000fe307021a3418001fc60e02307000003f8d1a08001fe0007f1a3408d1a00000fe24801124000001fc1120a0c9030003f85222040e1e0007f06481011e48000fe0c901,
  0x3f8d1e100121e0007f0c4c1052618000fe189810c4c00001fc4120a307890003f8d1e0870e060007f1a3c08d1e00000fe387020007f8001fc70e02387000003f852610412060007f14441031278000fe28881144400001fc41202209000003f852608312120007f0a4c0852600000fe2c8050e4830001fc1121a000ff0003f812620510120007f16402092218000fe1c905183c30001fc60e162c8030003f8b1e2830e2a0007f164010005fc000fe2c801164000001fc3120e1c9030003f892210001fe0007f0e481012618000fe1c9010e4800001fc5100e307830003f89220850e1e0007f12440892200000fe30781183c00001fc3120a347030003f81261060e120007f,
  0x184400001fc5120a249090003f8b2220114120007f1a402071278000fe289040007f8001fc41216348030003f8d1e28512060007f1a401031e60000fe348011a4000001fc51202289000003f8d1a4030c360007f1c3c10b2218000fe387811c3c00001fc1140e000ff0003f852628214060007f16442892230000fe10a02124830001fc2140210a000003f8b2210412120007f06502091e48000fe24905164418001fc1140a0ca030003f8b2208001fe0007f164408b2200000fe0ca01065000001fc6100a249030003f852620114060007f124810d1e18000fe24901124800001fc1140208a000003f892228610060007f025010003fc000fe04a01025000001fc6100230800,
  0xa540852a00000fe20a020007f8001fc4140220a000003f8d2210314120007f144c10f1e18000fe28981144c00001fc7100a10a830003f8d2208002fe0007f1a4408d2200000fe10a81085400001fc21416000ff0003f8f1e10710060007f0e502092618000fe388021e3c18001fc71002388000003f8f1e08512120007f1e3c08f1e00000fe1ca010e5000001fc70e1a2c9030003f892610001fe0007f164810d1a48000fe2c901164800001fc3140a00a830003f892608214120007f124c0892600000fe00a81005400001fc5120e3870c0003f891e50314060007f184420003fc000fe18a021a4030001fc3140218a000003f8922383121e0007f18441052630000fe30881,
  0x3f852a285121e0007f1a4820f1e30000fe3c8071c4430001fc1160a349030003f872a10612120007f1a4810b2618000fe349011a4800001fc0160a000ff0003f872a08116060007f0e540872a00000fe08b020c5430001fc1160208b000003f8b2610016060007f1c4410007fc000fe388811c4400001fc0160200b000003f8b2608001fe0007f164c08b2600000fe3c8011e4000001fc4140e18a830003f8d2220710120007f0c541052a18000fe18a810c5400001fc6120a20a060003f8926286101e0007f0a5428003fc000fe30904144c30001fc4140a2c9090003f852a10612060007f0e5040d2218000fe309020a5418001fc61202309000003f852a08414060007f,
  0xe5800001fc3142200b830003f8d260860c360007f1a4c08d2600000fe00b81005c00001fc7120a000ff0003f892a10514120007f165020f2218000fe38904125418001fc016162ca030003f892a08712060007f12540892a00000fe2ca01165000001fc71202389000003f8f2210001fe0007f1c4450b2248000fe408041e4418001fc5140e3090c0003f8f2208810060007f1e4408f2200000fe40802124890001fc81002408000003f872a20016120007f0a5810003fc000fe14b010a5800001fc5140a309830003f8926383122a0007f184c10d2230000fe30981184c00001fc1160e18a890003f8b2620514060007f1e404072a18000fe28a020007f8001fc5140228a00,
  0x12581052e18000fe24b01125800001fc4160e000ff0003f8b2a081161e0007f165408b2a00000fe408871e4830001fc6140e389830003f852e100161e0007f1c4c10f1e48000fe389811c4c00001fc4160a30a060003f852e08001fe0007f0a5c0852e00000fe20b04145430001fc6140a3c9030003f8d2620416060007f1e481032e18000fe3c9011e4800001fc4160220b000003f8f2228614060007f204410003fc000fe40881204400001fc6140230a000003f832e106121e0007f145410d2618000fe28a81145400001fc514160017f0003f832e08810120007f065c0832e00000fe00b850007f8001fc7120e1cb030003f8d26104122a0007f0e581092a18000fe1cb01,
  0x3f912220714060007f105c20f2618000fe38a02185430001fc7140238a000003f8b2a28218060007f105c1091290000fe20b81105c00001fc2180210c000003f8f2610001fe0007f18542112218000fe28b041e4c18001fc8120a30a830003f8f2608516060007f1e4c08f2600000fe30a81185400001fc5160228b000003f912210812060007f026020003fc000fe40902224418001fc81202409000003f912208018060007f22440912200000fe04c01026000001fc0180200c000003f852e20416120007f1a5020b2a18000fe24b050007f8001fc7102634a030003f832e28614120007f1a501092a30000fe34a011a5000001fc8101a24b030003f8b2a10012360007f,
  0x185460001fc2181628b830003f813210616060007f145c1092a48000fe28b81145c00001fc6160230b000003f813208001fe0007f02640813200000fe3ca011e5000001fc5161618c060003f832e40714120007f204c20d2a18000fe44905000bf8001fc3180a409830003f8f2628218120007f204c10003fc000fe40981204c00001fc01816449030003f8d2a10318060007f22481052278000fe44901224800001fc3180218c000003f8d2a08516120007f1a5408d2a00000fe14c050007f8001fc2180e2cb030003f8f2620812120007f16581091e78000fe2cb01165800001fc7140a14c030003f832e38018120007f0a601052e30000fe14c010a6000001fc2180a000ff,
  0x1e5408f2a00000fe24c051a5830001fc8140a18c830003f912240001fe0007f0c641112618000fe18c810c6400001fc0162e24c030003f813228814060007f126010d2a30000fe24c01126000001fc8140240a000003f912610616120007f1a5810003fc000fe34b011a5800001fc3181620c060003f912608912060007f224c0912600000fe489021c5430001fc91202489000003f8132205142a0007f08642033218000fe20c040007f8001fc6160e10c830003f8d2a28418060007f086410f1e60000fe10c81086400001fc4180220c000003f833210318120007f1c541013218000fe38a811c5400001fc6160a000ff0003f8332081162a0007f06640833200000fe30b04,
  0x3f8d2e08001fe0007f1a5c08d2e00000fe40a81205400001fc7160e4890c0003f87322021a060007f225020f2648000fe10d021e5448001fc21a0210d000003f8132386142a0007f225010003fc000fe44a01225000001fc7160a489830003f8f2a203181e0007f244c1073218000fe48981244c00001fc5180a24c090003f912628716060007f02682033230000fe38b020007f8001fc7160238b000003f873210518060007f026810f2a18000fe04d01026800001fc5180228c000003f873208912120007f0e640873200000fe30b81185c00001fc8140e000ff0003f8f2a107141e0007f1c5450b2a48000fe18c851e5418001fc6161640a060003f8f2a08418120007f,
  0x46c00001fc9140a00d830003f912a088141e0007f22540912a00000fe00d81006c00001fc6180a38b830003f932610914060007f1c5c10003fc000fe38b811c5c00001fc9140248a000003f932608618060007f264c0932600000fe30c021e5830001fc6180230c000003f8d2e2021a120007f20544093218000fe18d040007f8001fc5181644a090003f91263831a060007f1e5820f2a30000fe18d020a6830001fc31a0218d000003f893210612360007f1e5810d2e18000fe3cb011e5800001fc21a0e000ff0003f893208716120007f12640893200000fe40a85126060001fc9121a14d030003f8d2e10518120007f0a6810005fc000fe14d010a6800001fc21a0a40a83,
  0x245410f2e18000fe48a81245400001fc914164ca030003f912a28712360007f265010003fc000fe4ca01265000001fc6181624d030003f8f2e103182a0007f126810b3218000fe24d01126800001fc8160e00d890003f8f2e087161e0007f1e5c08f2e00000fe34c050007f8001fc31a1640b060003f8b3210914120007f1a602033618000fe08d87166418001fc8160a34c030003f8b3208618120007f166408b3200000fe34c011a6000001fc91222000ff0003f833610816060007f1e585112a18000fe40b02066c18001fc8160240b000003f83360831a120007f066c0833600000fe00d851c5c30001fc6180e08d830003f912a10001fe0007f046c1132618000fe08d81,
  0x3f8d3210718120007f166810003fc000fe2cd01166800001fc11c0a20d830003f8d32086181e0007f1a6408d3200000fe20d81106c00001fc01c0a48a890003f89324011c060007f205c2073618000fe08e020007f8001fc11c0208e000003f8f2e2801c060007f205c1033630000fe40b81205c00001fc01c0200e000003f873610002fe0007f26504073248000fe28d040e6c18001fc7180a000ff0003f87360851a060007f0e6c0873600000fe28d02245430001fc51a0228d000003f8f2e20718060007f225810f2a48000fe44b01225800001fc7180238c000003f833628001fe0007f18641132630000fe30c81186400001fc31a1a48a830003f8b3220816120007f,
  0xe7000001fc8180240c000003f893620612420007f146c1112e18000fe28d81146c00001fc61a0a3cc090003f8d3228a14120007f1c642073630000fe30d040007f8001fc9160e38c830003f912e1061a060007f1c641093618000fe38c811c6400001fc61a0230d000003f912e08018360007f225c0912e00000fe14e05186460001fc9160a000ff0003f89361011c120007f0a702132a18000fe48b04126c18001fc7181614e030003f893608916060007f126c0893600000fe14e010a7000001fc9160248b000003f932a10001fe0007f1e6020d3218000fe50a04265418001fc11c0e3cc030003f932a08a14060007f26540932a00000fe3cc011e6000001fca140250a00,
  0xa740853a00000fe44c01226000001fc41c0e0017f0003f813a2011c1e0007f087420f3218000fe48b850007f8001fc61a1610e830003f8d3238818120007f08741093630000fe10e81087400001fc41c0a48b830003f8f3210318360007f245c1013a18000fe48b81245c00001fc5182e000ff0003f8f320841c060007f1e6408f3200000fe20e021e6060001fc41c0220e000003f813a1061a120007f26581033648000fe4cb01265800001fc11c1a50a830003f813a08001fe0007f02740813a00000fe50a81285400001fc8180a48a8f0003f912e2021a2a0007f0e702112a48000fe40c04126c48001fc61a0e1ce030003f932a28818060007f0e7010003fc000fe1ce01,
  0x3f8d360871a120007f1a6c08d3600000fe40c870007f8001fca142250b060003f932e1061a1e0007f186c4152a18000fe18e87265c18001fca160a44c090003f932e08912360007f265c0932e00000fe50b040c7430001fc71a0e000ff0003f952a10a16060007f20642073648000fe50b022a5418001fca160250b000003f952a089161e0007f2a540952a00000fe40c81206400001fc71a0a18e830003f8d3240001fe0007f0c741053a18000fe18e810c7400001fc61a1a30d830003f813a2871a060007f186c1092690000fe30d81186c00001fc71a0238d000003f853a109142a0007f226020003fc000fe48b870a7418001fc7182244c030003f853a086182a0007f,
  0x7f8001fc81a0240d000003f8d362861c060007f285c1152a30000fe50b81285c00001fc61c0230e000003f893a10918120007f2a581113218000fe54b012a5800001fc21e0a000ff0003f893a0841c1e0007f12740893a00000fe10f04067830001fc11e0e38d0c0003f91321021e060007f245c7093648000fe10f02226418001fc21e0210f000003f913208001fe0007f22640913200000fe2ce051e6830001fc11e0a0cf030003f932e20a16120007f067810d3618000fe0cf01067800001fc9180a2ce030003f813a3811e060007f167010003fc000fe2ce01167000001fc11e0208f000003f8d3610918060007f1e681132e18000fe3cd011e6800001fc9180248c00,
  0x226810f3618000fe44d01226800001fc41e0220f000003f8b3a0831e120007f167408b3a00000fe00f81007c00001fc11e1a000ff0003f8f361081a120007f1a7020f3248000fe48c851e6c18001fc21e1634e030003f8f360861c120007f1e6c08f3600000fe34e011a7000001fc31e0e48c830003f853a40001fe0007f24641013a48000fe48c81246400001fc81a0e18f060003f91322871a1e0007f147420d3630000fe4cc05000bf8001fc31e0a28e830003f893a2021e120007f147410003fc000fe28e81147400001fc81a0a4cc030003f87365831e060007f26601132e30000fe4cc01266000001fc31e0218f000003f91322081a060007f285c2093a18000fe40d02,
  0x3f9132400125a0007f0c7c1133218000fe18f810c7c00001fc71c0e000ff0003f8b3a28b16120007f26642932a60000fe40d85127830001fca180e38e060003f93321041e120007f206c2152a48000fe24f05266418001fc71c0a40d830003f933208001fe0007f26640933200000fe40d81206c00001fca180a24f030003f8b3a2071c060007f12781152e18000fe24f01127800001fc71c0238e000003f913238a18060007f087c10003fc000fe10f81087c00001fca180250c000003f952e109181e0007f1a7040b3a18000fe58b042a5c18001fc41e0a00d9b0003f952e08b16060007f2a5c0952e00000fe58b020007f8001fcb160258b000003f8b3a1041e060007f,
  0x68000001fc0200a000ff0003f8d3a20120060007f28642113618000fe090022a6030001fc12002090000003f8b3a38020060007f286410005fc000fe50c81286400001fc02002010000003f913610001fe0007f167810d3a18000fe2cf01167800001fc71c1654c030003f91360871a2a0007f226c0913600000fe54c012a6000001fc91a0e58b830003f8d3a10718360007f2c5c10003fc000fe58b812c5c00001fc21e223ce030003f8d3a0831e1e0007f1a7408d3a00000fe3ce011e7000001fc91a0a24f090003f93322071c120007f206c40d3648000fe48d040007f8001fc41e1610f890003f952e2891a060007f0c7c20f3630000fe48d021a7060001fc91a0248d00,
  0x2a640953200000fe58c04246c30001fc0201628f830003f972e10b18060007f147c10f3648000fe28f81147c00001fcb180258c000003f972e08001fe0007f2e5c0972e00000fe150051e7060001fc81c0e48d830003f952e40120120007f246c1093e18000fe48d81246c00001fc61e0a150030003f913628020120007f0a8010003fc000fe150010a8000001fc81c0a2cf090003f893e1061e060007f286440b3278000fe30f02127c18001fc61e0230f000003f893e0881c060007f127c0893e00000fe40e020007f8001fc81c0240e000003f91362041e1e0007f26681033678000fe4cd01266800001fc1200a0d0030003f952e383125a0007f06801133230000fe0d001,
  0x3f83420871e060007f06840834200000fe40e81207400001fc71e0238f000003f933610001fe0007f048410b3e18000fe09081048400001fca1a0e010830003f933608420060007f266c0933600000fe01081008400001fc42002210000003f8b3e10b18120007f246c50003fc000fe34f07167c18001fca1a0a3ce0f0003f8b3e0831e2a0007f167c08b3e00000fe50d041a7830001fc81c1648d890003f972e20a1a060007f22702153218000fe50d020007f8001fca1a0250d000003f893e2891a1e0007f22701152a60000fe44e01227000001fca182234f030003f95321061e120007f1a781172e18000fe34f011a7800001fcb180a000ff0003f95320881c120007f,
  0x227418001fc5200a50d830003f913a08001fe0007f22740913a00000fe50d81286c00001fc420163cf030003f893e40520060007f1e781054218000fe3cf011e7800001fc52002290000003f93362871e120007f2a6820003fc000fe5cc072c6430001fc0202254d030003f85421061e1e0007f2a6810d3a48000fe54d012a6800001fc91c0a010890003f854208420120007f0a840854200000fe48e040007f8001fc71e0e58c830003f93362091c060007f2c641034218000fe58c812c6400001fc91c0248e000003f893e38002fe0007f2e601172e30000fe5cc012e6000001fc71e0a000ff0003f834210a1a120007f20742133618000fe38f04068418001fcb181640e83,
  0x24741173218000fe48e81247400001fc81e0a60c060003f913a28b1a060007f1c7c2054230000fe58d02246c90001fcb1a0258d000003f97321081e060007f1c7c10003fc000fe38f811c7c00001fc81e0240f000003f973208c18060007f2e640973200000fe21081108400001fcc180260c000003f913a20520120007f26702074218000fe58c8b0007f8001fc91c164ce030003f85422891a2a0007f26701034230000fe4ce01267000001fc4201a54d090003f874210918360007f2c645113a18000fe3cf070e8418001fc5200e000ff0003f87420851a420007f0e840874200000fe50d851e7830001fc71e16290060003f913a1091c120007f286c20912d8000fe3cf05,
  0x3f854240222120007f1a8020f3e18000fe191042a6c48001fc81e16350030003f913a38322060007f1a8010003fc000fe350011a8000001fc32202191000003f8f3e1061e2a0007f227810b3e48000fe44f01227800001fc2220e0017f0003f8f3e08a1c060007f1e7c08f3e00000fe50e020007f8001fca1c0250e000003f83424081e120007f0a881153618000fe151010a8800001fc2220a310060003f854238c18120007f2a6c2913a30000fe11104247430001fc6200a000ff0003f953610222060007f10844153248000fe111022a6c18001fc22202111000003f953608620060007f2a6c0953600000fe310021c7c30001fc62002310000003f8b3e40001fe0007f,
  0x188400001fc91e0a091830003f81461081e1e0007f048c10003fc000fe09181048c00001fc7200a54e030003f81460891e060007f028c0814600000fe54e012a7000001fc91e0248f000003f933a20720060007f207c20b4218000fe390020007f8001fc72002390000003f8f3e28322120007f207c1153630000fe40f81207c00001fcb1a1a58d830003f8b4210003fe0007f2c6c1133a18000fe58d812c6c00001fc22216000ff0003f8b4208a1c120007f168408b4200000fe60c852a60c0001fc3220e5cd030003f933a10b182a0007f2e681034248000fe5cd012e6800001fc91c2260c830003f933a08001fe0007f26740933a00000fe60c81306400001fc3220a60c0c,
  0x267820003fc000fe3d007207c60001fc5220a4cf030003f973610918420007f26781193218000fe4cf01267800001fcc1a0a310890003f973608522060007f2e6c0973600000fe291020007f8001fc52202291000003f993210c1a060007f1e8020f3678000fe60d02326418001fcc1a0260d000003f99320891e120007f32640993200000fe3d0011e8000001fc3221a000ff0003f814620720120007f28742034618000fe25105188430001fc5202650e830003f8b42286201e0007f28741093690000fe50e81287400001fc91e0e251030003f834610001fe0007f12881014618000fe25101128800001fc7200e310830003f834608b1a1e0007f068c0834600000fe31081,
  0x3f834638024060007f02901193230000fe05201029000001fc02402012000003f874620b1c120007f108c2153a18000fe48f850007f8001fcc1a16211830003f97362861c420007f108c1034260000fe21181108c00001fc8200a48f830003f953a1061e360007f247c1074618000fe48f81247c00001fcb1c0e000ff0003f953a08820060007f2a740953a00000fe41002188460001fc82002410000003f874610c1a120007f16881153648000fe2d101168800001fcb1c0a3d0090003f874608001fe0007f0e8c0874600000fe58e04267830001fc5220e48f0c0003f993220b1c060007f1e804173618000fe58e02000bf8001fcb1c0258e000003f8346283221e0007f,
  0xa9030001fc32402192000003f9536585221e0007f2c742153a30000fe152050007f8001fc2240e58e830003f933e10a1e120007f2c7410f4218000fe58e812c7400001fcb1c1a152030003f933e08024120007f267c0933e00000fe152010a9000001fc2240a000ff0003f8f42102222a0007f2e702094618000fe112041e8418001fca1e0e5ce030003f8f4208224060007f1e8408f4200000fe5ce012e7000001fc22402112000003f894610001fe0007f306c2133a48000fe64d05128c18001fca1e0a60d830003f894608820120007f128c0894600000fe60d81306c00001fc0240a64d030003f953a20a1e060007f326810003fc000fe64d01326800001fca1e0250f00,
  0x287c2193618000fe60e040007f8001fc9200e50f830003f933a58c1c060007f287c10f4230000fe50f81287c00001fcc1c0260e000003f993610324120007f2c7450b4618000fe68d04326c18001fc9200a000ff0003f993608d1a060007f326c0993600000fe68d022a7830001fcd1a0268d000003f8b4610920060007f208420005fc000fe49002168c18001fc92002490000003f8b4608001fe0007f168c08b4600000fe41081208400001fc91e2654f030003f933e20b1c1e0007f2a781034648000fe54f012a7800001fc3240a5ce090003f894628224120007f267c38003fc000fe192042c7430001fc024164cf0f0003f8f4220324060007f2e704133e18000fe19202,
  0x3f8d4610524060007f12904034278000fe292021a8c18001fc52402292000003f8d4608c18360007f1a8c08d4600000fe4d0051e8830001fcb1e0a000ff0003f973a20120420007f26802114218000fe58f04129030001fc920164d0030003f993628b1e060007f268010f3690000fe4d001268000001fcb1e0258f000003f914210001fe0007f1e881173a18000fe3d1011e8800001fc22232252030003f914208d1a120007f22840914200000fe25201129000001fcc1c0e092830003f973a10920120007f049410003fc000fe09281049400001fc32416311830003f973a080241e0007f2e740973a00000fe31181188c00001fcc1c0a54f090003f8b46207202a0007f,
  0x109400001fca200a5cf030003f8b4640002fe0007f2e781074a18000fe5cf012e7800001fc8220e000ff0003f8d4628a20060007f1c8c2114230000fe51002248430001fca2002510000003f874a10524120007f1c8c10f4248000fe391811c8c00001fc8220a60e830003f874a08001fe0007f0e940874a00000fe60e81307400001fcc1c1a490830003f8d4620822060007f24841153e18000fe49081248400001fc82202411000003f914228b1e120007f327010003fc000fe64e01327000001fcd1a1a68d830003f953e103241e0007f346c10d4618000fe68d81346c00001fc5240a252090003f953e085222a0007f2a7c0953e00000fe292040007f8001fcb1e0e09289,
  0x32740993a00000fe550012a8000001fc1260e000ff0003f9b3610d1c060007f2e785134218000fe68e02366c18001fcd1c0268e000003f9b3608b1e1e0007f366c09b3600000fe5100a2c7c30001fc1260a0d3030003f934210001fe0007f069810b4648000fe0d301069800001fc0260a312060003f934208126060007f26840934200000fe093022a7890001fc12602093000003f8f4250026060007f2c7c10003fc000fe58f812c7c00001fc02602013000003f914238624060007f1c8c40d4630000fe312022e7830001fc62402312000003f874a20822120007f10942074278000fe5cf050007f8001fc52416212830003f953e28c1c1e0007f109410f2ac0000fe21281,
  0x3f993a28a201e0007f0e982134230000fe39204306cc0001fc9220e1d3030003f973e10724060007f0e981092ad8000fe1d3010e9800001fc72402392000003f973e08001fe0007f2e7c0973e00000fe51081288400001fc9220a60f060003f993a20d1c120007f208c2114248000fe49104366c48001fcc1e0a411830003f934228922060007f208c10003fc000fe41181208c00001fc92202491000003f9b3620c1e060007f2c7c5193a18000fe60f022a8030001fcc1e0260f000003f8f4258126120007f14942153a60000fe550050007f8001fcd1a26292830003f993a10026120007f149411b3618000fe29281149400001fcd1c0a550030003f993a08624120007f,
  0x2a8418001fc72416510120003f954208b1e2a0007f2a840954200000fe3d205347430001fcd1a2e64f030003f814e10001fe0007f32781114618000fe64f01327800001fcb200e3d2030003f814e081261e0007f029c0814e00000fe3d2011e9000001fc9221668e830003f914610724120007f347410003fc000fe68e81347400001fcb200a6ce030003f9146086241e0007f228c0914600000fe6ce01367000001fc3223e0017f0003f973e20b20060007f28844153e48000fe590020007f8001fcb2002590000003f8b4658922120007f2e7c39b3630000fe510870e9830001fc1261a392060003f874a40c1e120007f208c4173e18000fe1d305288430001fc7240a000ff,
  0x1c9411b3648000fe392811c9400001fca220a412060003f954228001fe0007f0c9c2114630000fe51104248c30001fc8240a193830003f8d4a20a22060007f0c9c1054e18000fe193810c9c00001fca2202511000003f814e28824060007f2e8010003fc000fe5d0012e8000001fc82402412000003f854e10c1e1e0007f248c10d4a18000fe49181248c00001fcb20163d2090003f854e08526060007f0a9c0854e00000fe293020007f8001fc52602293000003f8d4a105242a0007f307c2154218000fe64f071a9418001fc0262260f830003f8d4a08024360007f1a9408d4a00000fe60f81307c00001fc9221a000ff0003f954210b20120007f36704014e18000fe64f05,
  0x3f8f4a10001fe0007f2a881193e18000fe551012a8800001fc6260a3d20f0003f8f4a08e1c120007f1e9408f4a00000fe31304000bf8001fcd1e0e392890003f993e10626060007f229020003fc000fe31302327c18001fc62602313000003f993e086242a0007f327c0993e00000fe45201229000001fcd1e0a193890003f934250a22120007f248c51b3a18000fe68f040007f8001fcd1c2670e060003f854e28d1e060007f2c842154230000fe68f021c9430001fcd1e0268f000003f9b3a10324360007f2c841193a48000fe590812c8400001fca220e000ff0003f9b3a08e1c060007f367409b3a00000fe70e020c9c30001fce1c0270e000003f854e207241e0007f,
  0x149c30001fc2280e6cf030003f854e40128120007f36781174218000fe6cf01367800001fc9240a70e830003f8f4a28c20120007f387410003fc000fe70e81387400001fc2280a293830003f974210924060007f149c1114648000fe29381149c00001fc92402492000003f974208228060007f2e840974200000fe114020007f8001fc22802114000003f8f4a20626120007f1a981094e18000fe353011a9800001fc1280a0d4030003f854e3831e5a0007f06a01074a60000fe0d40106a000001fcc200a000ff0003f894e10128060007f02a020f4a18000fe09402129c18001fc12802094000003f894e08c20060007f129c0894e00000fe0540102a000001fcc200261000,
  0x2a8c0954600000fe61081308400001fc42802214000003f914a10328120007f269020003fc000fe59108229418001fc924164d2030003f914a08024420007f22940914a00000fe4d201269000001fcb220e6cf090003f9b3a40b202a0007f328020b4e18000fe68f870007f8001fc3280e650030003f974228d1e1e0007f32801094e30000fe65001328000001fcb220a194060003f8b4e10924120007f387440d4a48000fe59104169c18001fc3280a000ff0003f8b4e08b22060007f169c08b4e00000fe59102367830001fcb2202591000003f974220328060007f347c1154248000fe68f81347c00001fc32802194000003f894e28001fe0007f36782193e30000fe70e85,
  0x3f954628a24060007f08a410003fc000fe1148108a400001fca2402512000003f9b3e109241e0007f249411d3a18000fe49281249400001fce1e0a610890003f9b3e08428120007f367c09b3e00000fe70f040007f8001fce1c265d1030003f9d3a10e1e060007f2e8810342a8000fe5d1012e8800001fce1e0270f000003f9d3a08624360007f3a7409d3a00000fe2540112a000001fc4280e000ff0003f914a201281e0007f26904154618000fe3d305308430001fc32816214060003f8b4e28c201e0007f1e9820005fc000fe61085387460001fc4280a3d3030003f954610001fe0007f1e981114a18000fe3d3011e9800001fc7242e610830003f954608428060007f,
  0x229800001fcc2202611000003f934a0891e4e0007f26940934a00000fe2d4051c9c30001fc8242e492120003f855220d20120007f16a02194218000fe393850007f8001fce1e162d4030003f9b3e28a24120007f16a01154260000fe2d40116a000001fc4281a393830003f994210c1e360007f1c9c1055218000fe393811c9c00001fcd200e000ff0003f994208b221e0007f32840994200000fe11487308460001fca240e591830003f855210e1e120007f2c8c1094e48000fe591812c8c00001fcd200a512060003f855208001fe0007f0aa40855200000fe69004249430001fca240a6cf0f0003f9d3a20d20060007f08a421b3e18000fe69002366cd8001fcd200269000,
  0x34841174618000fe69081348400001fc02a02015000003f8952082282a0007f12a40895200000fe6d0050007f8001fc6280e453090003f974610c22120007f368020f4e18000fe74f072e8c18001fcd201a6d0030003f974608002fe0007f2e8c0974600000fe6d001368000001fc6280a000ff0003f8f4e101282a0007f387c20b4e48000fe314041e9c18001fcc220e70f830003f8f4e08628060007f1e9c08f4e00000fe70f81387c00001fc62802314000003f914a40001fe0007f3a781134a18000fe74f013a7800001fcc220a552030003f8552284281e0007f2a9011b3e30000fe552012a9000001fca2416453030003f934a10c22060007f229810003fc000fe45301,
  0x3f994240728060007f209c41b3e48000fe394020007f8001fc72802394000003f895228926120007f0aa820f4e30000fe41387328830001fca2422155030003f85524002a120007f0aa811d3a48000fe155010aa800001fcb240a000ff0003f974628b222a0007f328820f4a60000fe5920406a830001fc9260e651030003f895220b24060007f328810936d8000fe65101328800001fcb2402592000003f8f4e28001fe0007f209c1134a30000fe41381209c00001fc9260a0d5030003f974620d201e0007f06a81095218000fe0d50106a800001fc02a0a512830003f855238926060007f289410003fc000fe51281289400001fc92602493000003f89521002a060007f,
  0x7f8001fcd2202691000003f954a2042a060007f2e9021b4218000fe215023a7c48001fc42a02215000003f895238f1e120007f2e9010d4690000fe5d2012e9000001fce200e000ff0003f9b4210728120007f308c4154a18000fe1d505368418001fcb2416710060003f9b42086281e0007f368409b4200000fe61187269830001fce200a1d5030003f954a10001fe0007f0ea811d3e18000fe1d5010ea800001fc7280e78f060003f954a08e20060007f2a940954a00000fe71002129120001fce2002710000003f9d3e10b24120007f269810003fc000fe4d301269800001fc7280a611830003f9d3e08f1e060007f3a7c09d3e00000fe61181308c00001fcf1e0278f00,
  0x3a8011b4230000fe750013a8000001fc52a02295000003f835610924360007f3c7c1194618000fe78f813c7c00001fca260e000ff0003f835608828060007f06ac0835600000fe41402249c30001fc82802414000003f99461042a120007f2c9410f4e48000fe592812c9400001fca260a015830003f994608001fe0007f328c0994600000fe0158100ac00001fcd220e493830003f895240a26060007f249c1054e78000fe49381249c00001fca2602513000003f954a289261e0007f3a7c58003fc000fe5d207229890001fcd220a215060003f9b422002a1e0007f26985134a48000fe691042e9030001fc42a0a0017f0003f9d3e28d22060007f368438b4e60000fe69102,
  0x3f974a08c24120007f2e940974a00000fe45405368830001fc82816000ff0003f8556207205a0007f22a02134e18000fe6d105249c60001fc72822454030003f83562852a120007f22a011b3690000fe4540122a000001fcc240e6d1030003f934e10001fe0007f36881055618000fe6d101368800001fca2616612060003f934e08828120007f269c0934e00000fe7108506a890001fcc240a394830003f855610c222a0007f1ca410003fc000fe394811ca400001fcb2422710830003f855608c24060007f0aac0855600000fe71081388400001fcc2402612000003f994620a26120007f3a802035618000fe295040007f8001fc42a16750030003f9d3e3852a060007f,
  0x1aa800001fcf200a000ff0003f9d4208b26060007f3a8409d4200000fe593022a90c0001fcb2602593000003f9f3e10f20060007f329021b4248000fe790023e7c18001fcf2002790000003f9f3e08001fe0007f3e7c09f3e00000fe65201329000001fc52a1a315060003f974a20a261e0007f10ac20f5218000fe69187000bf8001fc62a0a215830003f934e289262a0007f10ac10003fc000fe2158110ac00001fcc24166d1090003f8f521062a060007f22a04174a18000fe315021ea418001fc62a02315000003f8f5208d221e0007f1ea408f5200000fe454070007f8001fc52a16691830003f974a1042a1e0007f348c1094e78000fe69181348c00001fca261a71089,
  0x26a021b4618000fe395042a9c18001fcf20164d4030003f954e0872a060007f2a9c0954e00000fe4d40126a000001fc72a02395000003f9b4610001fe0007f20a44194648000fe11604368c18001fce220e3150c0003f9b460822c060007f368c09b4600000fe11602249c90001fc22c02116000003f9d4220f20120007f14ac10003fc000fe2958114ac00001fce220a612830003f934e38c241e0007f30941174a30000fe61281309400001fc02c0a001ff0003f9f3e20e22060007f20a421d4218000fe711020007f8001fce2202711000003f8f522802c060007f20a410f4e60000fe4148120a400001fc02c02016000003f9d421062a120007f1aa811f3e18000fe35501,
  0x3f994a10d24120007f3a8810005fc000fe751013a8800001fce221a315830003f994a08001fe0007f32940994a00000fe3158118ac00001fc22c16790830003f915220a262a0007f3c841134e48000fe790813c8400001fcd240e7d0030003f9b462872a120007f3e8010003fc000fe7d0013e8000001fcb261a692060003f954e2062a1e0007f26a04115218000fe5d305368c48001fcd240a612120003f9b425822c120007f2e9821d4230000fe692040007f8001fc72a0e5d3030003f915210d24060007f2e981154e18000fe5d3012e9800001fcd2402692000003f9152080245a0007f22a40915200000fe4d405329060001fc72a0a000ff0003f954e10e22120007f,
  0x3e8060001fc02c22096830003f815a10001fe0007f04b410d5618000fe0968104b400001fcc260a6d2030003f815a08a28120007f02b40815a00000fe6d201369000001fcb2622751090003f8d5610c26060007f12b020003fc000fe613021aac18001fcc2602613000003f8d5608c242a0007f1aac08d5600000fe2560112b000001fca280e790890003f994a20e221e0007f388c20f5248000fe593850007f8001fcd2416711830003f99465802c1e0007f388c1154e30000fe71181388c00001fca280a593830003f9f3e4002a360007f2c9c1194a18000fe593812c9c00001fc62a22000ff0003f915228a28060007f3a8821b4630000fe514023c8430001fca280251400,
  0x3a8c09d4600000fe2d60522a830001fcf220a196830003f93522052c120007f0cb411f4218000fe196810cb400001fcc26162d6030003f815a28f22060007f16b010003fc000fe2d60116b000001fcf2202791000003f9f421062a2a0007f22a81135218000fe4550122a800001fc52c0e6d2090003f9f4209020060007f3e8409f4200000fe810020007f8001fd02002810000003f935210c26120007f34941035a18000fe69281349400001fc52c0a554030003f935208f1e360007f26a40935200000fe554012aa000001fca2816000ff0003f835a1052c060007f12b04015a18000fe2960206b418001fc52c02296000003f835a0872a1e0007f06b40835a00000fe6d205,
  0x3f9b4a0822c2a0007f369409b4a00000fe61381309c00001fc92a0a594060003f8f5620c261e0007f10b420003fc000fe4950428a430001fcb280a216830003f815a3892a060007f10b41135230000fe2168110b400001fc92a02495000003f9d4620b28060007f28a420f5618000fe594020007f8001fcb2802594000003f9f4228e24060007f28a41035a30000fe5148128a400001fce2402712000003f8f5610002fe0007f16b041d4618000fe653051eac18001fc52c16000ff0003f8f5609020120007f1eac08f5600000fe2d6070cb430001fcf220e653030003f9d4610f202a0007f32981154e48000fe65301329800001fcd2422791060003f9d4608001fe0007f,
  0x12b448001fc72c02396000003f9b4a28f221e0007f2ea010003fc000fe5d4012ea000001fcd260a791830003f95521002a420007f3c8c10d5648000fe791813c8c00001fc02e0a613890003f955208d26060007f2aa40955200000fe693020007f8001fcd2602693000003f9b4a2002e060007f3e881095a18000fe7d1013e8800001fc02e02017000003f9f423892a120007f408411d4630000fe81081408400001fcf221a000ff0003f895a10b28120007f20ac21b4a18000fe4950812b418001fc42a3a415830003f895a08e24120007f12b40895a00000fe4158120ac00001fc92a0e7910c0003f9b4a10001fe0007f309c2194a48000fe71208369418001fcb280e61383,
  0x2ca410003fc000fe594812ca400001fca2a02515000003f9b4a3892a1e0007f1eb01115260000fe3d6011eb000001fc32e0a0017f0003f91562072c120007f38942194e18000fe197040007f8001fc02e16712830003f95522832e060007f38941095a30000fe71281389400001fc32e02197000003f994e1062a360007f2ea04115618000fe15705329c18001fc72c0e000ff0003f994e08d26120007f329c0994e00000fe75205309c60001fc92a1a157030003f91561002e120007f0ab81035a48000fe157010ab800001fc72c0a752030003f915608001fe0007f22ac0915600000fe752013a9000001fcd260e4950c0003f9f424072c060007f2ea02155218000fe39602,
  0x3f8d5a10f24060007f349c11f4618000fe69381349c00001fcf2402792000003f8d5a0882c060007f1ab408d5a00000fe416020007f8001fc82c02416000003f9f4610a2a120007f18b44214218000fe6d3073e8c18001fd0220a614060003f9f4608000a20007f3e8c09f4600000fe81104369830001fcc280a000ff0003fa14211022060007f1eb040f5648000fe81102428418001fd02202811000003fa14208c28060007f42840a14200000fe614022ca430001fcc2802614000003f935250001fe0007f369811d4648000fe6d301369800001fca2a0a316830003f915628b26360007f18b41155230000fe3168118b400001fc32e0e594830003f994e20a2a060007f,
  0x1cb430001fc52e0e555090003f9d4a20e26060007f32a02035e18000fe713020007f8001fce2602713000003f8d5a2832e1e0007f32a01214230000fe6540132a000001fc52e0a396830003f835e10f24120007f1cb411d4a18000fe396811cb400001fd02216000ff0003f835e0852e060007f06bc0835e00000fe297022aa830001fc52e02297000003f9d4a10d24360007f04bc1095a48000fe0978104bc00001fcf240e017830003f9d4a08001fe0007f3a9409d4a00000fe0178100bc00001fc82c0e555030003f9f4621022120007f2aa810d5a18000fe555012aa800001fcf240a416060003f915638c28120007f349c20003fc000fe79204389460001fc82c0a69383,
  0xebc2835e30000fe496040007f8001fcb2a0e2d7090003f875e1092c060007f3e9021b4e18000fe496020ebc18001fc92c02496000003f875e0831e7e0007f0ebc0875e00000fe7d2013e9000001fcb2a0a000ff0003f9b4e10e26120007f408c2194e48000fe59504369c18001fcf241a811830003f9b4e08b2a060007f369c09b4e00000fe81181408c00001fcb2a02595000003f8f5280001fe0007f42881055e18000fe85101428800001fce260e7920c0003f9d4a2852e120007f16b820d5a30000fe65407000bf8001fcd26262d7030003f855e10a2a1e0007f16b810003fc000fe2d70116b800001fce260a017890003f855e0892a2a0007f0abc0855e00000fe71304,
  0x3f855e3832e2a0007f26b011b4e30000fe4d60126b000001fcc28265d5030003f9556109245a0007f2ea811f4648000fe5d5012ea800001fcd280e000ff0003f95560852e1e0007f2aac0955600000fe41685309cc0001fcb2a16753030003f815a7092c120007f3a981214248000fe753013a9800001fcd280a416830003f9b4e28001fe0007f20b41055e30000fe4168120b400001fca283a5550f0003f875e20d28060007f10bc21b3ea8000fe69402369c48001fcd2802694000003f9d4a38b2a120007f10bc10003fc000fe2178110bc00001fc52e1a792830003f9b4e20f241e0007f3c941075e18000fe792813c9400001fc92c0a6d21b0003f855e2882c1e0007f,
  0x2cac00001fcd281a6d4030003f9f4a08030120007f3e9409f4a00000fe6d40136a000001fd0240a000ff0003f9952210222a0007f389c4214618000fe8120406c030001fc1300e891060003f955629024060007f428c28005fc000fe8120214bc30001fd02402812000003fa14610001fe0007f06c02195218000fe89104428c18001fc1300a0d8030003fa14609122060007f428c0a14600000fe0d80106c000001fd12202891000003f995210130060007f14bc10003fc000fe2978114bc00001fc13002098000003f995208030060007f32a40995200000fe71381389c00001fc03002018000003f835e40d28120007f26b02155618000fe5d5050007f8001fc92c164d603,
  0x2cac5075e48000fe694853a9c18001fc1301a000ff0003f9d4e08a2c120007f3a9c09d4e00000fe3178524b430001fcf260e694830003f9b4a7002e360007f34a411b4e48000fe6948134a400001fcc2a0e317830003f955638001fe0007f18bc1195230000fe3178118bc00001fcf260a496830003f9f4a20d281e0007f24b411f4278000fe4968124b400001fcc2a0a516060003fa14628f26060007f1eb820003fc000fe793022cac30001fcf2602793000003f875e40c2a060007f1eb811f4a18000fe3d7011eb800001fcc2a02615000003f995228a2c060007f2cac2155630000fe516020007f8001fca2c02516000003f9f4a10130120007f2cac1035a78000fe59581,
  0x3f97562082e120007f40942135a18000fe65505429030001fcc2a1a812830003f9d4e28430120007f40941154e90000fe81281409400001fce280a655030003f935a10001fe0007f32a81175618000fe6550132a800001fc82e0e852030003f935a08e28060007f26b40935a00000fe85201429000001fce2802714000003f9756101301e0007f448c10003fc000fe89181448c00001fc82e0a556030003f9756080301e0007f2eac0975600000fe556012ab000001fc4300a496890003f95564082e060007f18bc41d4e18000fe417020007f8001fc82e02417000003f995238430060007f3a9c2a14260000fe2180234a430001fc43002218000003f9d4e10c2a120007f,
  0x3c9c30001fca2c22596060003f856210530120007f30ac21b36d8000fe793850ac418001fcb2c0a615830003f856208001fe0007f0ac40856200000fe6158130ac00001fce2816793830003f816220b2c060007f3c9c11b5218000fe793813c9c00001fcb2c02596000003f935a28f261e0007f08c410003fc000fe1188108c400001fd02422298060003f9b5210c2a1e0007f40944016218000fe7d30536a418001fc5300a852090003f9b5208e28120007f36a409b5200000fe298040007f8001fc430167d3030003f816210530060007f3e981095a78000fe7d3013e9800001fc53002298000003f816208002fe0007f02c40816200000fe0188100c400001fce280e000ff,
  0x2ab40955a00000fe7148138a400001fc6300e892060003fa14a10001fe0007f3aa04234618000fe69508429418001fd1240a318060003fa14a08e281e0007f42940a14a00000fe8920424b490001fc6300a8918f0003fa34611124060007f3c9c50003fc000fe89202468c18001fd12402892000003fa34608630060007f468c0a34600000fe318020cc430001fc63002318000003f856220b2c120007f3aa020f5e18000fe695040007f8001fc53016754030003f9b5228d2a060007f3aa011b4e60000fe754013aa000001fcd2a02695000003f8f5e10f24360007f0cc41056218000fe198810cc400001fcb2c0e000ff0003f8f5e0882c360007f1ebc08f5e00000fe61585,
  0x3f915e08001fe0007f22bc0915e00000fe7540d32a890001fcd2a1a6d5030003f995621026120007f36a811f4e18000fe6d50136a800001fd12416714890003fa14a28f262a0007f3e9c28003fc000fe3580726b830001fc630166950c0003f9f4e10c2a2a0007f38a44195618000fe4d7053e9c18001fd0260e0017f0003f9f4e08a2c2a0007f3e9c09f4e00000fe358050007f8001fcd2a164d7030003f995611124120007f26b81155a18000fe4d70126b800001fd0260a358030003f995608630120007f32ac0995600000fe358011ac000001fc82c3a000ff0003f955a11026060007f38a42214a18000fe813022ab418001fd02602813000003f955a08d2a120007f,
  0x429800001fca2e0e3d8030003f915e28132120007f1ec011f4e30000fe3d8011ec000001fcc2c0e892830003f9d5210f28120007f449410003fc000fe89281449400001fca2e0a8d2030003f9d52086301e0007f3aa409d5200000fe8d201469000001fcc2c0a6d5090003f915e20a2e060007f4290a1b5248000fe517020007f8001fca2e02517000003f9f4e28c2c060007f2cb42155a30000fe6160214c430001fcc2c02616000003f856240012a20007f2cb41115e18000fe596812cb400001fcf280a000ff0003f995628132060007f14c42214a30000fe0990236a830001fc13202099000003f915e10f28060007f14c411542d8000fe2988114c400001fcf280279400,
  0x3ea02175a18000fe21902000bf8001fc43202219000003f915e38830060007f3ea010003fc000fe7d4013ea000001fc83002418000003f975a10f24420007f2ab81234648000fe557012ab800001fce2a0a3d8090003f975a09122360007f2eb40975a00000fe715040007f8001fc3320e1d9030003f955a40e2a060007f0ec811b4e78000fe1d9010ec800001fce2a02715000003f9f4e38030360007f409c1115e30000fe81381409c00001fc3320a000ff0003f9d5220a2e120007f469040f5e48000fe199041ec030001fcf28167148f0003f995638332060007f42982095a90000fe19902449430001fc33202199000003fa34640001fe0007f429811d5218000fe85301,
  0x3fa34a111242a0007f1cc410003fc000fe398811cc400001fcf2822458030003fa34a09224060007f46940a34a00000fe4580122c000001fd22402912000003f935e20432120007f2ab851b5618000fe794850007f8001fce2a167d4090003f975a28830120007f3ca421b42c0000fe2190826b890001fc0303a794830003f9b5610c2a360007f3ca41135e18000fe794813ca400001fc4320e000ff0003f9b56081321e0007f36ac09b5600000fe7d4071ec060001fc8300e219060003f935e10e2a120007f2cb47155a48000fe5570726bc18001fc4320a418060003f935e08001fe0007f26bc0935e00000fe219042ab830001fc8300a6d50f0003f9f4e40432060007f,
  0x38ac00001fd0280a755090003f8f6210930060007f28bc41d5248000fe498021ec418001fc93002498000003f8f6209028060007f1ec408f6200000fe814020007f8001fd02802814000003f816620e2a1e0007f16c81214e18000fe2d90116c800001fcd2c0a119830003f975a39224120007f08cc1135e30000fe1198108cc00001fd1260e000ff0003fa14e10d2c060007f28bc2016618000fe69602429c18001fcd2c02696000003fa14e083321e0007f429c0a14e00000fe5178128bc00001fd1260a755030003f816610001fe0007f3aa81234a18000fe755013aa800001fc43216616830003f816609126060007f02cc0816600000fe6168130b400001fd1260289300,
  0x48941195660000fe91281489400001fcf2a02795000003f9f5220a2e2a0007f20c42195a18000fe5d7070007f8001fc6320e418830003f8f6228c2c2a0007f20c41214e30000fe4188120c400001fd1261a319060003f995a10930120007f38ac41f5218000fe5d70532b418001fc6320a000ff0003f995a09028120007f32b40995a00000fe319040ccc30001fd2241a5d7030003f9f5210632060007f2eb810005fc000fe5d7012eb800001fc63202319000003f9f5208001fe0007f3ea409f5200000fe7158522c060001fd0280e199830003f975a40d2c120007f0ccc10f6218000fe199810ccc00001fc9300a715830003f8166288301e0007f38ac10003fc000fe71581,
  0x3f995668732060007f2cbc2195a30000fe399020007f8001fc73202399000003f9d5610c2e060007f2cbc1096618000fe597812cbc00001fcc2e02617000003f9d5608f2a120007f3aac09d5600000fe8540142a000001fd22422000ff0003f896610d2c1e0007f489441b5648000fe8938512cc18001fc63216418890003f8966083322a0007f12cc0896600000fe91287469830001fcf2a0e893830003fa34a40001fe0007f449c1135e48000fe89381449c00001fcf282e795060003f9f52291261e0007f469820f6230000fe91285000ff8001fcf2a0a8d3030003f995a20632120007f469810003fc000fe8d301469800001fc93016912830003f816638f2a060007f,
  0x7f8001fcc2e1615a030003f935e58a30120007f0ad01096630000fe15a010ad000001fce2c0a7d5030003f8b6610002fe0007f3ea81056278000fe7d5013ea800001fc1340e000ff0003f8b6608e2c060007f16cc08b6600000fe716021ec0c0001fce2c02716000003fa14a70c2e120007f06d02214e48000fe6968740a430001fc1340a0da030003f896628001fe0007f06d011d5260000fe0da0106d000001fca300a7950c0003f9d5620134060007f40a42016648000fe09a0212cc48001fc1340209a000003f9f5238a30060007f40a410003fc000fe8148140a400001fca3002518000003f8966209301e0007f34b411d5618000fe6968134b400001fcc2e0a91212,
  0x2ac041b5a18000fe7958726c418001fd1280a8540f0003f93620892a5a0007f26c40936200000fe894043cac30001fce2c16000ff0003f9b5a11128060007f0ed02234e18000fe8940236b418001fd12802894000003f9b5a08c2c360007f36b409b5a00000fe1da010ed000001fc7321a795830003fa34e10001fe0007f3cac1254a18000fe795813cac00001fd2260a558030003fa34e08e2c120007f469c0a34e00000fe558012ac000001fca3016657030003fa54a11226060007f32b810003fc000fe6570132b800001fd22602913000003fa54a08f2a1e0007f4a940a54a00000fe15a053ea830001fce2c0e498120003f995a40134120007f0ad020b6618000fe7d505,
  0x3fa14a80c1e7e0007f1ccc11d5648000fe399811ccc00001fd02a0a000ff0003f936228d2e060007f22c82234e30000fe697022ac060001fcd2e02697000003fa1522102a060007f22c81096648000fe4590122c800001fd02a02815000003f9b5a28001fe0007f30bc1254a30000fe6178130bc00001fc4340e199950003f936221128120007f3ab02215218000fe6570b36b448001fd22616756030003fa34e28a301e0007f3ab010003fc000fe756013ab000001fc4340a795890003fa152109302a0007f0ed04136218000fe21a0442a418001fd1280e558090003fa15208434060007f42a40a15200000fe21a020007f8001fc4340221a000003f936211226120007f,
  0x2ec000001fc9320a000ff0003f8f6610534120007f46a02036a18000fe499041ecc18001fd02a168d4030003f8f6608932060007f1ecc08f6600000fe8d40146a000001fc93202499000003f836a10001fe0007f489c21f5618000fe9530506d418001fc5340e913830003f836a08d2e120007f06d40836a00000fe91381489c00001fce2c22953030003f9f561102a120007f4a9810003fc000fe953014a9800001fc5340a716830003f9f5608f2a2a0007f3eac09f5600000fe7168138b400001fcd2e0e0017f0003f8b6640534060007f28c42035ea8000fe29a020007f8001fc5340229a000003fa15228830360007f28c411b5a30000fe5188128c400001fcd2e0a39983,
  0x3ab409d5a00000fe4198542a830001fc6340e4d9030003f876a10f2c120007f26c811b5a48000fe4d90126c800001fc5341a419830003f876a08001fe0007f0ed40876a00000fe4198120cc00001fc6340a855030003f995e201342a0007f42a81156218000fe8550142a800001fcf2c0e8d4090003f836a28634060007f36b820003fc000fe31a0244a430001fc6340231a000003f956210c2a4e0007f36b81195e18000fe6d70136b800001fcf2c0a913890003f9562084341e0007f2ac40956200000fe796040007f8001fc9320e894830003f995e10f2c060007f44a410f6618000fe8948144a400001fcf2c02796000003f995e09224360007f32bc0995e00000fe5d801,
  0x3f9d5a29228060007f3eb01155a90000fe7d6013eb000001fd22802914000003fa54e10001fe0007f40ac4234a78000fe993044a9c18001fcf2c1a618060003fa54e09326060007f4a9c0a54e00000fe99302000bf8001fd32602993000003f9d5a212262a0007f34bc10003fc000fe6978134bc00001fd02a22419890003f836a38c30060007f3ab43995e30000fe618022ec060001fcc3002618000003f876a205341e0007f40ac21d5a18000fe4d9070007f8001fcf2c16815830003f956228634120007f40ac10f6630000fe8158140ac00001fc7322e6d7090003f9d5a10930360007f44a45076a18000fe4d9053ab418001fcc2e2e000ff0003f9d5a08d2e1e0007f,
  0x2ec418001fc2360211b000003f976208001fe0007f2ec40976200000fe6580132c000001fd12a0a796830003fa35220e2e120007f3cb41036a48000fe796813cb400001fc0360a7d6090003fa54e2912a060007f02d820003fc000fe8950214d430001fd12a02895000003f995e40036060007f02d81235218000fe05b0102d800001fc0360201b000003f9b5a59326120007f14d421d5a30000fe7d6070007f8001fd2280e29a830003fa35210f2c1e0007f14d41214e78000fe29a8114d400001fce2e0a914060003fa35208c30120007f46a40a35200000fe7170420cc60001fd2280a000ff0003f836a40e2e060007f3eb02254e18000fe7170242a860001fce2e0271700,
  0x4c9c1076a48000fe993814c9c00001fd02a2e19b060003f93660902c060007f26cc0936600000fe8160242a890001fd02c02816000003fa15620236120007f3ab810003fc000fe757013ab800001fc0361631a830003fa54e38336060007f18d41235230000fe31a8118d400001fc3360219b000003f9762205342a0007f32c04215618000fe559050007f8001fc2360e7170c0003f8b666912a120007f2ac821b5a60000fe658073eb060001fd3261a559030003fa15610036120007f2ac81176218000fe559012ac800001fc2360a000ff0003fa15608d2e2a0007f42ac0a15600000fe11b043cb430001fd12a0e29a890003f976210236060007f32c020f6648000fe11b02,
  0x3f8d6a21128360007f12d811f5a18000fe25b0112d800001fcd300e717830003f93662912a1e0007f38bc10003fc000fe7178138bc00001fcb320a8d5030003f9f5a100361e0007f46a810d6a18000fe8d50146a800001fcd300a618120003f9f5a08b32060007f3eb409f5a00000fe599020007f8001fcb3202599000003f8d6a10d30060007f48a42096678000fe698021ad418001fcd3002698000003f8d6a08336120007f1ad408d6a00000fe9148148a400001fd02c0e000ff0003fa54e40e2e1e0007f4aa02136618000fe993853cb460001fc23616954030003fa156292281e0007f4aa010005fc000fe954014aa000001fd02c0a993830003f936610001fe0007f,
  0x36c000001fcf2e0e5d9030003f996210934060007f2ec810003fc000fe5d9012ec800001fc9340249a000003f9962083361e0007f32c40996200000fe8560142b000001fcf2e0a25b090003fa15640a2e4e0007f28cc40b6678000fe797040007f8001fcd3016717890003f9f5a28f2e060007f12d840f6660000fe7970244ac30001fcf2e02797000003f976240c2a5a0007f38bc4235248000fe8958528cc30001fc03622000ff0003f8d6a28b32120007f44ac2136630000fe5198512d830001fc3361a895830003f9f5a20d30120007f44ac1035ad8000fe8958144ac00001fce2a4a519830003fa15638001fe0007f28cc11f5660000fe5198128cc00001fcb320e25b03,
  0x26d010003fc000fe4da0126d000001fd3262e19b830003fa74e2122a060007f0cdc1255218000fe19b810cdc00001fd22a02915000003f996228b321e0007f4aa429d5a60000fe816850007f8001fcf2e16994060003fa55210934120007f40b42274e18000fe2db074aa418001fd3280a816830003fa55208002fe0007f4aa40a55200000fe8168140b400001fc33622000ff0003fa74e11328060007f08dc20f6a18000fe994024e9c18001fd32802994000003fa74e08f2e120007f4e9c0a74e00000fe11b8108dc00001fcb321a2db030003f8f6a10001fe0007f16d81196218000fe2db0116d800001fc9340a6d8030003f8f6a0902c1e0007f1ed408f6a00000fe6d801,
  0x3f916a083362a0007f22d40916a00000fe896042ccc30001fce300a8551b0003fa3562112c060007f10dc21f5a48000fe896020007f8001fd12c02896000003f996238e30060007f10dc1274e30000fe21b8110dc00001fce3002718000003f8f667122a120007f2ccc1235618000fe599812ccc00001fcc320a000ff0003fa55228e2c420007f3eb820f6a30000fe6190436c060001fcb32227d7030003fa35610c32060007f3eb81095ad8000fe7d7013eb800001fcc3202619000003fa35608001fe0007f46ac0a35600000fe4da050cdc30001fcf2e1a915060003fa55221328120007f26d02136648000fe19b854e9c48001fd22a0a4da030003f8f6a2912a2a0007f,
  0x4aa800001fd12c160017f0003f9b6208a34120007f36c409b6200000fe9d4050007f8001fc7360e994830003f896e20d302a0007f4ca41215a18000fe994814ca400001fc934229d4030003f936658c30360007f4ea01235630000fe9d4014ea000001fc7360a000ff0003fa15a1112c120007f2ccc5096e18000fe39b0442b418001fcc321651a060003fa15a08736060007f42b40a15a00000fe39b0226d060001fc7360239b000003f896e10001fe0007f3cbc1116a18000fe797813cbc00001fd12c0e9150c0003f896e08a34060007f12dc0896e00000fe51a0212d890001fca340251a000003f916a10c32120007f16d870003fc000fe5998722d418001fd12c0a71806,
  0x46b021d5a78000fe9948b0007f8001fd328268d6030003f9b6228038120007f46b01215a30000fe8d60146b000001fc2380a955090003fa35640036360007f02e040b6e18000fe11c0448ac30001fd02e0e000ff0003f976268238060007f16dc2896e30000fe11c021ed830001fc2380211c000003f8b6e10c321e0007f48ac2274e48000fe3db0516dc18001fd02e0a915830003f8b6e08001fe0007f16dc08b6e00000fe9158148ac00001fc0380a3db030003fa14ea102e060007f1ed811b6218000fe3db011ed800001fd02e02817000003f896e28038060007f02e010003fc000fe05c0102e000001fc0380201c000003f9b621122a1e0007f4aa81196248000fe95501,
  0x3f8d6e10836120007f30cc4214ea8000fe896871adc18001fcb340a31b890003f8d6e08336360007f1adc08d6e00000fe59a0444b430001fcd320e000ff0003f9f5e20b34060007f38c42254e78000fe59a0230cc30001fcb340259a000003f9962587361e0007f38c411b5a90000fe7188138c400001fcd320a896830003f916a40001fe0007f44b411f5e18000fe8968144b400001fc8360a619830003f8b6e28d32060007f30cc11b6230000fe6198130cc00001fcd3202699000003f9f5e10836060007f18dc20003fc000fe41b023ebc18001fc8360241b000003f9f5e08f2a4e0007f3ebc09f5e00000fe31b8118dc00001fc2380e3db090003f8b6e2102e120007f,
  0x40bc00001fd22c02916000003f996610f30120007f36c81255618000fe6d90136c800001fcb3416000ff0003f996609428120007f32cc0996600000fe25c0530cc60001fd32a0e39b830003fa55610c322a0007f1cdc1215a48000fe39b811cdc00001fcf300e25c030003fa55608001fe0007f4aac0a55600000fe25c0112e000001fd32a0a798060003f8d6e20b34120007f28d42275218000fe99504000bf8001fcf300a51a830003f8b6e3932a060007f28d410003fc000fe51a8128d400001fd32a02995000003fa75210f30060007f42b810d6e18000fe8570142b800001fcf3002798000003fa75209428060007f4ea40a75200000fea14020007f8001fd42802a1400,
  0x3ec01255630000fe7d8013ec000001fd32a1a000ff0003f837210538120007f16e02235a18000fe09c8506e418001fcf301a2dc030003f83720922c120007f06e40837200000fe2dc0116e000001fc9360e09c830003fa35a10001fe0007f04e411d6218000fe09c8104e400001fc5380e01c830003fa35a08d321e0007f46b40a35a00000fe01c8100e400001fc9360a29c060003f9d62108361e0007f44b470003fc000fe49b043ac418001fc5380a916060003f9d6208936060007f3ac409d6200000fe49b0236c830001fc9360249b000003fa55620538060007f40bc2196618000fe29c020007f8001fc5380229c000003fa7522922c060007f40bc1274e60000fe81781,
  0x3fa15e0912e120007f42bc0a15e00000fea14874ea830001fcc340e995830003f857220236420007f4cac10005fc000fe995814cac00001fce320a61a060003f837228001fe0007f4ea821d6230000fe7190434cc30001fcc340a9d5030003fa75240e32060007f4ea81057218000fe9d5014ea800001fce3202719000003fa35a28c34060007f50a410003fc000fea148150a400001fcc340261a000003f857210f301e0007f34cc11f5e48000fe6998134cc00001fc5381601c890003f85720912e060007f0ae40857200000fe897020007f8001fd12e02897000003fa35a20934360007f3ec02037218000fe09c8716e030001fc836227d8030003fa75238936120007f,
  0x36cc18001fc7380239c000003f9b6609030060007f36cc09b6600000fe65a0132d000001fd03002818000003f9d6240001fe0007f48b42116e18000fe9d50b10e430001fca360a916830003f837238d322a0007f48b41057230000fe9168148b400001fcc3416995890003f916e10a36060007f10e420003fc000fe51b0222dc18001fca360251b000003f916e089361e0007f22dc0916e00000fe21c8110e400001fd12e169d5090003f996640e32120007f4ab02215e18000fe798850007f8001fcb3426956030003f857228c34120007f4ab01037230000fe956014ab000001fd32a22798830003fa15e1122a360007f3cc410d6e48000fe798813cc400001fce320e000ff,
  0x44bc1037248000fe8978144bc00001fd42a02a15000003fa95208001fe0007f52a40a95200000fe3dc011ee000001fc9362655b030003f976a20738120007f2ad81235a48000fe55b012ad800001fca361665a090003f8d6e59030120007f24dc20003fc000fe39c0846b830001fd22c2649b830003f9b6620f302a0007f24dc1176a18000fe49b8124dc00001fc7380e916890003f916e2912e1e0007f46b82215e30000fe65a070007f8001fd0300e8d7030003f976a10a36120007f46b811b6618000fe8d70146b800001fc7380a818060003f976a08f2a5a0007f2ed40976a00000fe39c0436c890001fd0300a000ff0003f9b6610738060007f32d02196648000fe39c02,
  0x3fa55a10001fe0007f42c02136e18000fe41c044ab418001fd32c0e858030003fa55a08838060007f4ab40a55a00000fe8580142c000001fc8380241c000003f936e1142a120007f0ae810003fc000fe15d010ae800001fd32c0a719830003f936e089362a0007f26dc0936e00000fe7198138cc00001fc13a0e55b090003fa9522132c060007f1ee04275618000fe996020007f8001fd32c02996000003f916e3922c2a0007f06e821b6630000fe3dc0744bc30001fc13a0a0dd030003fa75610002fe0007f06e81295218000fe0dd0106e800001fd42a0a000ff0003fa7560813a060007f4eac0a75600000fe09d022ad830001fc13a0209d000003fa9521142a060007f,
  0x36d000001fc8381655b0f0003fa15e5043a060007f40c420d7218000fe21d0248b490001fc43a0221d000003fa55a28f32120007f40c410003fc000fe8188140c400001fc13a1a917060003f8d721122a420007f0ae85116e48000fe1dd051ae418001fd22e0a858090003f8d7208838120007f1ae408d7200000fe917040007f8001fcf320e1dd030003fa55a2122e060007f0ee81215a78000fe1dd010ee800001fd22e02917000003fa35a5892a7e0007f4ab43a95230000fe858071ee060001fcf320a000ff0003f936e2132c120007f38cc4255a18000fe7990442c030001fd42a1641c060003fa75628f32060007f4ab428007fc000fe799020ae830001fcf320279900,
  0x2adc0956e00000fe29d022ad890001fc53a0229d000003f9d6621130060007f3ec810003fc000fe7d9013ec800001fd13002898000003fa55a383364e0007f4eb01196290000fe9d6014eb000001fcf321a0017f0003fa35e2043a120007f50ac21d6618000fea55050007f8001fd22e16a15830003f8d722932a360007f50ac1037260000fea158150ac00001fc8381aa55030003f9d6610f30360007f52a81235e18000fea550152a800001fc43a0e000ff0003f9d660813a1e0007f3acc09d6600000fe6da0542c060001fcf321621d060003fa35e1122e120007f36d021b6648000fe8d71146bc18001fc43a0a6da030003fa35e08001fe0007f46bc0a35e00000fe6da01,
  0x3f956e28038420007f26e010003fc000fe4dc0126e000001fce340a996890003fa16210c36060007f3ec85017618000fe61b0242c418001fcc360261b000003fa16208e34060007f42c40a16200000fe71a020007f8001fce340271a000003f817611130120007f4ab810f7218000fe957014ab800001fc43a1a01d830003f817608936360007f02ec0817600000fe01d8100ec00001fc53a0e000ff0003f8f72107382a0007f4eb04156e18000fe996851ee418001fd1300e29d060003f8f7208f321e0007f1ee408f7200000fe9d6073ec830001fc53a0a996830003f956e10001fe0007f4cb41295248000fe996814cb400001fd1300a8580f0003f956e0853a060007f,
  0x1ae800001fd0320a8d8030003fa9560952a060007f52ac0a95600000fe8d80146c000001fd52a02a95000003f857621032060007f48bc40d7248000fe819020007f8001fd03202819000003fa16228c34360007f0cec20f7230000fe917872cdc30001fc53a1a19d830003fa35e40c36120007f0cec1057618000fe19d810cec00001fc63a0a000ff0003f817628e34120007f2cdc2156e30000fe31d043ccc30001fc8382659b830003f85761063a060007f2cdc1093768000fe59b812cdc00001fc63a0231d000003f857608001fe0007f0aec0857600000fe9178148bc00001fce340e799830003f81762043a1e0007f3ccc1216218000fe799813ccc00001fcc360a4dc03,
  0x3ad04176e18000fe997043ecc18001fd032169169b0003f9f660932e060007f3ecc09f6600000fe997020007f8001fd32e02997000003f976e1122e2a0007f44c41275a18000fe8988144c400001fd130228d8090003f976e0952a120007f2edc0976e00000fe75a0532d830001fd42c0e000ff0003fa75a11032120007f3ad021b6a18000fe65b054eb418001fc63a1675a030003fa75a08f322a0007f4eb40a75a00000fe75a013ad000001fd42c0a65b030003f9b6a10001fe0007f32d81295618000fe65b0132d800001fd0320ea95060003f9b6a0942c060007f36d409b6a00000fea1602000bf8001fd42c02a16000003fa9561063a120007f1ae810003fc000fe35d01,
  0x3fa55e210321e0007f38d42216248000fe69b040007f8001fca363a71a830003f9f6628d36060007f38d41275a30000fe71a8138d400001fcd360269b000003f8576400365a0007f42c81255e18000fe8590142c800001fcc3622000ff0003f976e2932e120007f14ec21b6a30000fe55c0524e430001fd52a1a29d830003fa55e1063a1e0007f14ec10f7248000fe29d8114ec00001fd0321a55c030003fa55e08001fe0007f4abc0a55e00000fe55c012ae000001fd32e0e49c830003f976e2043a2a0007f24e411f6618000fe49c8124e400001fd42a32997060003f9b6a29030360007f3ecc28003fc000fea160a44c430001fd32e0a65b090003f9f6610c361e0007f,
  0x7f8001fc23c0e59c060003fa36210f34120007f50b421b6678000fea958746c418001fcb380aa16830003fa36209230120007f46c40a36200000fea168150b400001fc23c0a000ff0003f8b7620b38060007f52b02137218000fe59c0206f030001fcb380259c000003f976e3823c060007f52b010005fc000fea560152b000001fc23c0211e000003f937210001fe0007f54ac10b7618000fea958154ac00001fcf340a0de030003f93720942c1e0007f26e40937200000fe0de0106f000001fd2300a29d890003f8b7610f34060007f30dc20003fc000fe79a0216ec18001fcf340279a000003f8b7609230060007f16ec08b7600000fe61b8130dc00001fd2300291800,
  0x3ed010f7260000fe7da013ed000001fc43c0221e000003fa55e4033c120007f2ae081d6a18000fe8990428e430001fcb3816000ff0003fa36229132060007f4cbc2137230000fe8990236d830001fd13202899000003f9d6a1063a2a0007f4cbc1275a48000fe997814cbc00001fc33c0e51c830003f9d6a08001fe0007f3ad409d6a00000fe51c8128e400001fcd361a6db030003fa36220b38120007f36d811b6a48000fe6db0136d800001fc33c0aa56090003f93722823c120007f4eb820003fc000fe19e0438d460001fd230169d7030003f976e4033c060007f4eb81236218000fe9d7014eb800001fc33c0219e000003f8b762932e1e0007f46c429d6660000fea1685,
  0x3fab5608002fe0007f56ac0ab5600000fe9188148c400001fc93a0a000ff0003fa16610b381e0007f4ac04255a78000fe49d0442cc18001fc33c1a7da090003fa1660893a060007f42cc0a16600000fe49d021cec30001fc93a0249d000003f8b7640001fe0007f12f02255e48000fe39d854ac030001fc63a2e25e030003f9d6a29132120007f12f01216260000fe25e0112f000001fc43c0e39d830003fa75a50f341e0007f1cec10003fc000fe39d811cec00001fc33c16958030003f9372392301e0007f4ac01236230000fe958014ac000001fc43c0a6db090003f9d6a210322a0007f3ed021f6648000fe21e040007f8001fcc362e7da030003f8b763843c060007f,
  0x2ce400001fd42e0e000ff0003fa75e09034060007f4ebc0a75e00000fe81a0212f060001fd0340281a000003f817a1152c120007f46c811b5ad8000fe8d90146c800001fd42e0a2de030003f817a08001fe0007f02f40817a00000fe2de0116f000001fcc380a6db0f0003fab562142e060007f48c44295a18000fea170242cc48001fd42e02a17000003f9d6a38c38060007f3cd420003fc000fe61c0234dc30001fcc380261c000003fa95a1033c1e0007f3cd412b5618000fe79a813cd400001fd52c0a25e090003fa95a0932e2a0007f52b40a95a00000fea96040007f8001fc93a0e69b830003fab561152c060007f34dc1216618000fe69b8134dc00001fd52c02a9600,
  0x32e021b6e18000fe51d0242cc78001fca3a0251d000003fa75e2893a1e0007f32e011b6690000fe65c0132e000001fc63c0e899830003f9b6e10001fe0007f44cc1057a18000fe8998144cc00001fd3300a31e060003f9b6e09034120007f36dc09b6e00000fe9980436d890001fc63c0a8d9090003f857a11330060007f3ed080003fc000fe998020af418001fd33002998000003f857a0863c060007f0af40857a00000fe31e022ce430001fc63c0231e000003f817a2142e120007f20ec2275e18000fe59c850007f8001fd52c1641d830003fa95a28c38120007f20ec1216630000fe41d8120ec00001fd0340a59c830003fa75e10c36360007f2ce41017a18000fe59c81,
  0x3f977221232060007f52b81216648000fea570152b800001fd23202919000003fa75e38001fe0007f42d01057a30000fe85a0142d000001fc23c2ea96830003fa56220a3a120007f54b41177218000fea968154b400001fd33016ad6030003f9b6e28c381e0007f56b010003fc000fead60156b000001fc63c16899890003f97721033c2a0007f32e04256218000fe9980a2ee418001fca3a0e0017f0003f97720942c360007f2ee40977200000fe35e050007f8001fd1322651d060003fa56211330120007f1af020f7278000fe899874ac418001fca3a0a35e030003fa5620863c120007f4ac40a56200000fe35e011af000001fd03416000ff0003f857a20a3a060007f,
  0x40d400001fcf360e55d090003fa36610001fe0007f4ec02017a48000fe29e8546cc18001fcd380e9d8030003fa3660853a420007f46cc0a36600000fe9d8014ec000001fcf360a29e830003f897a21232120007f14f410003fc000fe29e8114f400001fcd380a85a090003f9b6e38f36060007f12f43a56230000fe79b022ae830001fcf360279b000003fa75e40d38060007f50bc2097a18000fe69c020007f8001fcd380269c000003f97722843c2a0007f50bc1274ec0000fea178150bc00001fcc382255d030003f897a10924a20007f2ae812b5648000fe55d012ae800001fd2320a000ff0003f897a090341e0007f12f40897a00000fe9190454b430001fc63c1aa5703,
  0x3adc09d6e00000fe6dc0136e000001fc83c0a79b0c0003f937621134060007f52b871b6e48000fe89a02000bf8001fd1340289a000003fa3662883c060007f06f820003fc000fe41e024cc430001fc83c0241e000003fa56240c36420007f06f81137618000fe0df0106f800001fc03e0a9d8090003fa16658b3a060007f4cc42097a30000fe59d020007f8001fcb3a0259d000003f93761003e060007f4cc41275a78000fe998814cc400001fc03e0201f000003f937608f36120007f26ec0937600000fe81a8542d060001fc63c22000ff0003f9b6e40d38120007f40d42236618000fe29e874ec030001fd2321681a830003f897a2893a2a0007f40d41095b20000fe81a81,
  0x3fa16a0962c120007f42d40a16a00000fe9198148cc00001fd52e0e5dd030003fa95e113302a0007f2ee810003fc000fe5dd012ee800001fd2322245e030003fa95e08f361e0007f52bc0a95e00000fe45e0122f000001fd52e0a6db1b0003f9d6e21134120007f28ec22b5a18000fea97040007f8001fc03e1651d830003f817a5952e060007f28ec1216660000fe51d8128ec00001fd52e02a97000003fab5a1033c360007f3ed811d6e18000fe7db013ed800001fd1340e000ff0003fab5a0962c060007f56b40ab5a00000feb16024ec060001fd62c02b16000003f9d6e1003e120007f4ac81153768000fe959014ac800001fd1340a6dc030003f9d6e08001fe0007f,
  0x4ec090001fc93c0a8da030003fa16a29430120007f46d010003fc000fe8da0146d000001fce380a79b830003fa7621093c060007f3cdc1236278000fe79b813cdc00001fc93c0249e000003fa76208e38060007f4ec40a76200000fe71c020007f8001fce380271c000003fa16a2003e1e0007f1cf411b66a8000fe39e811cf400001fc43e0aa18060003f9b6e589365a0007f42d439d6e30000fe21f0436e060001fd4300a000ff0003fa95e2043e060007f22f04216a18000fe21f0248cc30001fc43e0221f000003fab5a29430060007f42d428f7290000fea18022ee830001fd43002a18000003fa16a10001fe0007f48cc2295e18000fe5dd0542d418001fd1341691983,
  0x56b810003fc000fead70156b800001fc93c16b16830003fa16a38f362a0007f58b41256260000feb168158b400001fd3320ea95240003fab5a40d382a0007f3cdc50f7a18000fe49e0a0007f8001fd0360e999060003fa7622952e1e0007f1ef429b5af0000fe71c0a4cc490001fd3320a81b060003f8f7a1093c120007f46d04137648000fe999041ef418001fd0360a000ff0003f8f7a09332060007f1ef408f7a00000fe9990248cc60001fd33202999000003fa76221036060007f3ed870005fc000fe81b0246d030001fd0360281b000003fab5a38001fe0007f4ec43a95e30000fe8da053cdc30001fce380e49e060003f897a5043e120007f46d02276218000fe79b85,
  0x3f857e1093c1e0007f3ae041f6e18000fe65d050afc18001fc63e0a01f890003f857e08e381e0007f0afc0857e00000fe31f040007f8001fd62c2665d030003f9f6e1063e060007f32e811b7218000fe65d0132e800001fc63e0231f000003f9f6e0863c360007f3edc09f6e00000fea580152c000001fd33216000ff0003f9b721043e1e0007f3ae02256618000fea978536e418001fd0361675c030003f9b72094301e0007f36e409b7200000fe75c013ae000001fce381aa97830003fa56610001fe0007f54bc11d6e48000fea978154bc00001fd2322e01f830003fa56609332120007f4acc0a56600000fe01f8100fc00001fd62c22ad7030003f8f7a21036120007f,
  0x38e400001fc83c2e85b090003f9776210324e0007f56b87077e18000fe9d9050007f8001fc63e16a18890003f857e29234120007f4ec821b7230000fea580b1af830001fd430269d9030003f877e10002fe0007f4ec81177618000fe9d9014ec800001fc93c22000ff0003f877e093321e0007f0efc0877e00000fea188742d830001fd2340e35f030003f97761063e120007f1af81274ed8000fe35f011af800001fcf344691a060003f977608001fe0007f2eec0977600000fea188558b460001fd2340a85b030003f9f6e211342a0007f42d81057e18000fe85b0142d800001fc63e0ea18830003fa56629234060007f50c410003fc000fea188150c400001fd2340291a00,
  0x56bc2877e30000fe61d850007f8001fd33226b17060003fab5e10f38120007f30ec22d5a18000fe9998756bc18001fd62e0a61d830003fab5e08f36360007f56bc0ab5e00000fe61d8130ec00001fcd3a0e000ff0003fad5a1162e060007f40dc20f7a48000feb17025ab418001fd62e02b17000003fad5a094302a0007f5ab40ad5a00000fe81b8140dc00001fcd3a0a999830003fa95a80001fe0007f4ccc1236a18000fe999814ccc00001fcf380a55e030003f977628d3a060007f2af01057e30000fe55e012af000001fcd3a0269d000003fa36a10f38060007f38e420003fc000fe79c0246d418001fcf380279c000003fa36a0952a4e0007f46d40a36a00000fe71c81,
  0x3fa36a38040060007f3ee012d5a30000fe7dc013ee000001fc04002020000003f9d7211530120007f36e81296218000fe6dd0136e800001fcb3c0a000ff0003f9d72093322a0007f3ae409d7200000fe59e042af060001fd1360e69d0c0003fa96210b3c060007f4ec871b7248000fe59e0252c418001fcb3c0259e000003fa96208001fe0007f52c40a96200000fe95a051ef830001fd1360aa98060003fab5e2162e120007f4ad02256648000fe89b045ab448001fd5300a95a030003f977639136060007f4ad010003fc000fe95a014ad000001fd1360289b000003fad5a21530060007f1ef812b5e18000fe3df011ef800001fd53002a98000003fa36a28d3a120007f,
  0x22f800001fc340021a0000003fa56658003fe0007f2ef01296230000fe5de012ef000001fc2400e000ff0003fa76611432120007f28f42216e18000fe3df0d4ecc18001fcb3c1651e830003fa76608040120007f4ecc0a76600000fe51e8128f400001fc2400a6dd090003fa16e10001fe0007f18fc2197618000fe1200442dc18001fd4320e31f830003fa16e08240060007f42dc0a16e00000fe31f8118fc00001fc24002120000003f997610b3c120007f48d420003fc000fe6dd0732ec18001fd4320a91a830003f99760863c420007f32ec0997600000fe91a8148d400001fc0400a0017f0003fa96221432060007f3ee021d7218000fea19020007f8001fd43202a1900,
  0x54c412b5e48000fea988154c400001fd3340e000ff0003f957a09038060007f2af40957a00000fe81c023ce430001fd0380281c000003f8d7e20340120007f34ec12d5a48000fe69d8134ec00001fd3340aad8030003fa76628001fe0007f56c01197630000fead80156c000001fc2401679c830003f877e51334060007f3ce410d7e18000fe79c813ce400001fd3340299a000003fa16e291361e0007f58bc10003fc000feb178158bc00001fc93a4ab57030003f8d7e115301e0007f5ab81236a48000feb57015ab800001fc3400a31f890003f8d7e08240120007f1afc08d7e00000fe1a0040007f8001fc0401645f030003fa16e20340060007f22f81276618000fe45f01,
  0x3f8f7e10540060007f130041d7248000fe2a0021efc18001fc540022a0000003f8f7e0893e120007f1efc08f7e00000fe2600752c830001fcc3c0ea98890003f997640001fe0007f34ec5256a18000fea5905130030001fd3341661e060003fa76639038120007f52c820d7e30000fe26005000bf8001fcc3c0aa59030003fa56a10f382a0007f52c810003fc000fea590152c800001fcb3c22260030003fa56a08c3c060007f4ad40a56a00000fe26001130000001fcc3c0261e000003f9d7241334120007f56c04157a18000fe49f040007f8001fc3401681c060003f8d7e2893e060007f54c42276630000fe49f0234ec30001fc93e0249f000003f957a1093c360007f,
  0x2af0c0001fd72e02b97000003f818210b3c2a0007f05041276648000fe0a081050400001fd2360e9da030003f818208001fe0007f03040818200000fe9da014ed000001fc93e1a91b060003f8d7e40540120007f170021f7218000fe75d071efc48001fd2360a2e0030003fab5e591362a0007f170010003fc000fe2e001170000001fcc3c1649f0c0003f9f7211236060007f52c85197648000fe91b023ee418001fd2360291b000003f9f7208b3a420007f3ee409f7200000fea19850007f8001fc93e1675d030003fa766403401e0007f3ae810f7e18000fe75d013ae800001fc5400aa19830003f8d7e38c3c120007f50cc1177660000fea198150cc00001fd03816000ff,
  0x38ec10005fc000fe71d8138ec00001fd53202a99000003f917e10001fe0007f0d0412b6218000fe1a0810d0400001fca3e0e91b0c0003f917e0972e120007f22fc0917e00000fe120873ce490001fd6300e99a830003fab62113304e0007f4cd410003fc000fe99a814cd400001fca3e0ab18060003fab6208c3c1e0007f56c40ab6200000fe51f0450cc60001fd6300a85b1b0003f818220a3e060007f090422d5e18000fe51f020007f8001fca3e0251f000003f9f7229630060007f090410f7e30000fe12081090400001fd63002b18000003fad5e11236120007f17004018218000feb97045abc18001fc54016000ff0003fad5e0972e060007f5abc0ad5e00000feb9702,
  0x3fad5e38001fe0007f30f412b6230000fe61e8130f400001fd6301a49f830003f878221138060007f24fc1296618000fe49f8124fc00001fd1380289c000003f917e29532120007f110410003fc000fe22081110400001fd72e1a95b030003fa966112361e0007f4ad81078218000fe95b014ad800001fcd3c0a61e120003fa96608d3a360007f52cc0a96600000fe69e040007f8001fd5320e99a890003f878210d3c060007f40e421b7278000fe69e020f0418001fcd3c0269e000003f8782092305a0007f0f040878200000fe81c8140e400001fd5320a000ff0003fab6220a3e120007f38ec2117e18000fea99041efc78001fd2361a71d830003fad5e29532060007f,
  0x4ed418001fd13816b58030003fa76a08b3e060007f4ed40a76a00000feb58015ac000001fcb3e0259f000003f9d7610b3c360007f5cbc10003fc000feb97815cbc00001fd3342e91b830003f9d7608c3c2a0007f3aec09d7600000fe91b8148dc00001fd4340e49f890003fad5e41138120007f30f44098218000fe1a08d0007f8001fcd3c16a1a060003fa966296301e0007f13042a76660000fe61e8738ec60001fd4340a95b090003f898211530360007f11044177678000fea1a04130418001fd1380e000ff0003f898209434060007f13040898200000fea1a0224fc30001fd43402a1a000003fa96620d3c120007f30f420f7e48000fe49f85110430001fd1380a61e83,
  0x54cc1117e48000fea998154cc00001fc0420a8dc030003fa76a29336060007f46e010003fc000fe8dc0146e000001fd3360299b000003fa17220042060007f03081197a18000fe06101030800001fc04202021000003f9d7628840060007f56c82098230000fe420020007f8001fc84002420000003f997a10d3c1e0007f56c81217218000fead90156c800001fd1381a91b890003f997a08002fe0007f32f40997a00000feb188530f460001fcb3e0e000ff0003fa172105402a0007f58c42276a18000feb978742e418001fca3e22b18830003fa172095321e0007f42e40a17200000feb188158c400001fcb3e0a1a08f0003fa76a10001fe0007f5ac021d7618000fe59f04,
  0x3fa56e10242120007f34f410003fc000fe69e8134f400001fd03a0a71e060003fa56e08342060007f4adc0a56e00000fe1a1023cec30001fc342021a1000003f89824103a060007f52d02296648000fe81d020007f8001fd03a0281d000003f9d7638e3c060007f52d01217230000fea5a0152d000001fce3c0271e000003fab6250042120007f3cec1078248000fe79d813cec00001fc2420a000ff0003f997a28840120007f2ef82276a30000fe1210454cc30001fd3360e5df030003fa16e70242060007f2ef810009fc000fe5df012ef800001fc24202121000003fa17228001fe0007f28fc11d7630000fe51f8128fc00001fd3360aa99830003f997a211381e0007f,
  0x1d0430001fd2380291c000003fad62100421e0007f50d442f5e18000fe3a0855ac418001fd7300a0017f0003fad62088401e0007f5ac40ad6200000feb98040007f8001fce3c163a0830003faf5e11730060007f1d041157e18000fe3a0811d0400001fd73002b98000003faf5e08342120007f5ebc0af5e00000fea1a8544e430001fd3361a000ff0003f957e1103a120007f50d42098248000fe89c852afc18001fc24216a1a830003f957e08e3c120007f2afc0957e00000fea1a8150d400001fc3420e89c830003f9d7640001fe0007f44e41256e18000fe89c8144e400001fd03a0e1a1060003fa17238b3e1e0007f34f421f7260000fea5a0724fc90001fc3420a69e83,
  0x56cc3af5e30000fe4e00542e830001fc5420a9db090003f9f7621632120007f270022b6618000fe2a1040007f8001fd730164e0030003fad6228542060007f27001157e30000fe4e001270000001fc542022a1000003fab6611236360007f42e811f7618000fe85d0142e800001fd6320e000ff0003fab66094342a0007f56cc0ab6600000fe75e054ed830001fd2380eb19060003f9f7611730120007f3af02217248000fe9db053eec18001fd6320a75e030003f9f7608001fe0007f3eec09f7600000fe75e013af000001fd2380a9db030003faf5e21632060007f4ed812d6218000fe9db014ed800001fd63202b19000003f878259238060007f5ac428003fc000fe91c02,
  0x3f977e08a40060007f2efc0977e00000fe520020007f8001fca4002520000003fa96a11534120007f050c10f7e78000fe0a181050c00001fd6321a021830003fa96a08f365a0007f52d40a96a00000fe02181010c00001fd2381a000ff0003f818270a3e360007f21042237218000fe2e1054ed860001fd5340e420830003fab6628542120007f210412d5a90000fe42081210400001fce3c222e1030003fa37210001fe0007f17081256a78000fe2e101170800001fd5340ab58150003fa37208b3e2a0007f46e40a37200000fea9a0454cc90001fc5420e99b830003fab6621534060007f4cdc10003fc000fe99b814cdc00001fd53402a9a000003f8982583421e0007f,
  0x7f8001fd4360e89d060003f977e285421e0007f5ac82217260000febd8075cc430001fd13a0ab59030003f9f7640f3c120007f5ac81118218000feb59015ac800001fd4360a000ff0003fa96a2913a060007f5cc42237230000fe89d025ac0c0001fd13a0289d000003f918211436060007f5cc41157e48000feb98815cc400001fd43602a1b000003f918208001fe0007f23040918200000febd8015ec000001fca400e79e060003fa96a216321e0007f4ae02177e18000fe0a187000bf8001fcf3c0a95c030003fa372292381e0007f4ae010003fc000fe95c014ae000001fca400a2e1090003f977e10f3c060007f21044296a18000fe79e022efc18001fcf3c0279e00,
  0x3ef021b72a8000fe4a0873af418001fd534227de030003f9d7a089367e0007f3af409d7a00000fe7de013ef000001fc7420a000ff0003f878620540420007f56d02276e18000fe3a10448e430001fd43616ada030003fa96a38742060007f56d01276690000feada0156d000001fc742023a1000003fa76e10001fe0007f25041078618000fe4a081250400001fc2422e91c830003fa76e0913a120007f4edc0a76e00000fe91c8148e400001fd5323ab98890003f878611436120007f58cc20003fc000feb59070f0c18001fcf3c16b19830003f8786083422a0007f0f0c0878600000feb198158cc00001fd13a0e49f9b0003f91822103a2a0007f5ec042d6248000feb5905,
  0x3f997e10042360007f52d81138218000fea5b0152d800001fd3380e000ff0003f997e0913a1e0007f32fc0997e00000feada0b1f0830001fc742168dd030003f9382114361e0007f46e810005fc000fe8dd0146e800001fd3380a7de090003f938208001fe0007f27040938200000fe99c0454d430001fd4343a3e1030003f9d7a21338060007f1f081217618000fe3e1011f0800001fd3380299c000003fa76e28742120007f54d420003fc000fe7de074cdc90001fd13a1aa9a830003fa17610f3c1e0007f54d411d7a18000fea9a8154d400001fd4361a91c890003fa17608a401e0007f42ec0a17600000fe7de050007f8001fc7420e89d0c0003f9d7a117302a0007f,
  0x190c00001fd03c0a000ff0003fad6610e3e060007f50dc2257218000fe71f025acc18001fce3e0271f000003fad660903c060007f5acc0ad6600000fea1b8150dc00001fd03c0281e000003fa57210001fe0007f3cf412f6218000fe79e813cf400001fc8420ac18060003fa57209732060007f4ae40a57200000feb990236d9b0001fd73202b99000003faf6210842060007f1f0850003fc000fe421025ec418001fc84202421000003faf6209830060007f5ec40af6200000fec180252d830001fd83002c18000003f938221338120007f54d45197e18000fea5b050007f8001fc54046520120003fa176285422a0007f52d82157e60000fe99c0846e830001fc34232a5b03,
  0x2b040958200000fe91d0454ccf0001fd03c1689d890003fab6a1123a060007f4ee022166d8000fe91d0256d418001fd23a0291d000003fab6a08001fe0007f56d40ab6a00000fe9dc014ee000001fd6340ec180c0003fa17640e3e120007f0b102276e48000fe69f855acc48001fc84216162030003fa5722903c120007f0b1010003fc000fe162010b1000001fd6340a69f830003fad6620f3c2a0007f34fc1078648000fe69f8134fc00001fce3e0e91b240003faf6229634060007f44ec2197e30000feb1a020007f8001fd63402b1a000003fa57220842120007f44ec12d6618000fe89d8144ec00001fce3e0a321830003fa17639830120007f190c1138230000fe32181]

end GroemerDisks.Plane.Net.Arithmetic

-- GroemerDisks.Tables
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

namespace Arithmetic

def mark (d a : ℕ) : Bool :=
  let x := a%128
  let y := a/128%128
  let z := a/16384%128
  if x=127 then decide (d = 9^y*(3*(d/9^y/3)+2))
  else decide (d = x*x+3*y*y+3*z*z)

def block (d a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => mark d a && block (d+1) (a/2097152) k

def grid (d : ℕ) : List ℕ → Bool
  | [] => true
  | a::ls => block d a 100 && grid (d+100) ls

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
theorem verified : grid 0 blocks = true := by decide +kernel

def Classified (d : ℕ) :=
    (∃ x y z : ℤ, (d:ℤ) = form x y z) ∨ ∃ j m : ℕ, d = 9^j*(3*m+2)

theorem mark_ok (d a : ℕ) (h : mark d a = true) : Classified d := by
  unfold mark at h
  dsimp only at h
  split at h
  · exact .inr ⟨_,_,of_decide_eq_true h⟩
  left
  refine ⟨↑(a%128),↑(a/128%128),↑(a/16384%128),?_⟩
  have hh := of_decide_eq_true h
  unfold form
  rw [pow_two,pow_two,pow_two,← mul_assoc,← mul_assoc]
  exact_mod_cast hh

theorem block_ok {n d a k : ℕ} (h : block d a k = true) (hl : d ≤ n) (hu : n < d+k) :
    Classified n := by
  induction k generalizing d a with
  | zero => omega
  | succ k ih =>
    rw [block,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with e|e
    · exact e ▸ mark_ok _ _ h.1
    exact ih h.2 (by omega) (by omega)

theorem grid_ok {n d : ℕ} {ls : List ℕ} (h : grid d ls = true) (hl : d ≤ n)
    (hu : n < d+ls.length*100) : Classified n := by
  induction ls generalizing d with
  | nil => simp at hu; omega
  | cons a ls ih =>
    rw [grid,Bool.and_eq_true] at h
    rw [List.length_cons] at hu
    rcases lt_or_ge n (d+100) with hh|hh
    · exact block_ok h.1 hl hh
    exact ih h.2 hh (by omega)

theorem classify {d : ℕ} (hd : d < 14000) : Classified d :=
  grid_ok verified (by omega) (by rw [show blocks.length=140 by decide +kernel]; omega)
end Arithmetic

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Seeds
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

namespace Arithmetic

def hit (n a : ℕ) : Bool :=
  let p := a/4096
  let q := a/256%16
  let l := a/16%16
  let u := a%16
  let b := 2*(p+q)-(l+u)
  decide (l ≤ p ∧ l ≤ q ∧ u ≤ p ∧ u ≤ q ∧
    2*n+l*(l+1)+u*(u+1)=2*(p+1)*(q+1) ∧ (b+2)^2+3<12*n ∧ 12*n ≤ cap b)

def seeds (n : ℕ) : List ℕ → Bool
  | [] => true
  | a::ls => hit n a && seeds (n+1) ls

theorem get_seed {n i : ℕ} {ls : List ℕ} (h : seeds i ls = true)
    (hl : i ≤ n) (hu : n < i+ls.length) : ∃ a, hit n a=true := by
  induction ls generalizing i with
  | nil => simp at hu; omega
  | cons a ls ih =>
    rw [seeds,Bool.and_eq_true] at h
    rw [List.length_cons] at hu
    rcases hl.eq_or_lt with e|e
    · exact ⟨a,e ▸ h.1⟩
    exact ih h.2 (by omega) (by omega)

theorem short_frames {n : ℕ} (hn : 3 ≤ n) (hu : n ≤ 90) :
    ∃ f : Frame, f.realizes n (bestSteps n) := by
  obtain ⟨a,h⟩ := get_seed (show seeds 3 seedData = true by decide +kernel) hn
    (by rw [show seedData.length=88 by decide +kernel]; omega)
  unfold hit at h
  dsimp only at h
  obtain ⟨lp,lq,hp,hq,num,low,high⟩ := of_decide_eq_true h
  let f : Frame := ⟨_,_,_,_,lp,lq,hp,hq⟩
  have ht := f.count
  have hc : f.centers.card=n := by
    rw [f.centers_card]
    dsimp only [f] at ht ⊢
    omega
  have hg := threshold_bounds (show 2 ≤ n by omega)
  have hb : f.stepsCount=threshold n := le_antisymm (floor_bound low hg.2) (floor_bound hg.1 high)
  have hx : ¬Exceptional n (threshold n) := by
    rintro ⟨j,m,he⟩
    have he' : ((threshold n:ℤ)+3)^2+3=12*(n:ℤ)+9^(j+1)*(3*(m:ℤ)+2) := by exact_mod_cast he
    have hd := f.discriminant
    rw [hc,hb] at hd
    apply no_form ((f.p+f.q:ℤ)-2*(f.l+f.h)) ((f.p:ℤ)-f.q) ((f.l:ℤ)-f.h) m (j+1)
    unfold form
    linarith
  have hw := f.realizes_own
  rw [hc,hb] at hw
  rw [bestSteps,ite_eq_right hx]
  exact ⟨f,hw⟩

end Arithmetic

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Represent
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

namespace Arithmetic

def delta (n : ℕ) := cap (bestSteps n) - 12*n

theorem range_steps {n : ℕ} :
    threshold n ≤ bestSteps n ∧ bestSteps n ≤ threshold n+1 := by
  unfold bestSteps
  split <;> omega

theorem delta_eq {n : ℕ} (hn : 2 ≤ n) : cap (bestSteps n) = 12*n+delta n := by
  have hh := (threshold_bounds hn).2
  unfold delta cap at *
  have := Nat.pow_le_pow_left (Nat.add_le_add_right (range_steps (n:=n)).1 3) 2
  omega

theorem delta_bound {n : ℕ} (hn : 2 ≤ n) : delta n ≤ 4*bestSteps n+7 := by
  have h1 := (threshold_bounds hn).1
  have h2 := Nat.pow_le_pow_left (show bestSteps n+1 ≤ threshold n+2 by
    have := (range_steps (n:=n)).2
    omega) 2
  have he := delta_eq hn
  unfold cap at he
  nlinarith

theorem mod_three (a : ℕ) : (a^2%3=0 ∧ a%3=0) ∨ a^2%3=1 := by
  rw [sq,Nat.mul_mod]
  have h : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> decide

theorem skip {n : ℕ} (h : Exceptional n (threshold n)) :
    ¬Exceptional n (threshold n+1) := by
  obtain ⟨j,m,hj⟩ := h
  rintro ⟨k,r,hk⟩
  rw [pow_succ' 9,mul_assoc] at hj hk
  rcases mod_three (threshold n+3) with h|h <;>
    rcases mod_three (threshold n+1+3) with g|g <;> omega

theorem admissible {n : ℕ} (hn : 2 ≤ n) : ¬∃ j m : ℕ, delta n=9^j*(3*m+2) := by
  rintro ⟨j,m,hj⟩
  have he := delta_eq hn
  unfold cap at he
  rw [hj] at he
  cases j with
  | zero =>
    rw [pow_zero,one_mul] at he
    rcases mod_three (bestSteps n+3) with h|h <;> omega
  | succ j =>
    have ex : Exceptional n (bestSteps n) := ⟨j,m,he⟩
    unfold bestSteps at ex
    split at ex
    · exact skip (by assumption) ex
    contradiction

theorem large_frame {n : ℕ} (hn : 91 ≤ n) (hd : Classified (delta n)) :
    ∃ f : Frame, f.realizes n (bestSteps n) := by
  have hn' : 2 ≤ n := by omega
  have he := delta_eq hn'
  unfold cap at he
  have hs : 30 ≤ bestSteps n := by
    by_contra! h
    have ht := Nat.pow_le_pow_left (show bestSteps n + 3 ≤ 32 by omega) 2
    omega
  obtain ⟨x,y,z,h⟩ := hd.resolve_right (admissible hn')
  have hi : 7*delta n ≤ (bestSteps n)^2 := by
    have ht := delta_bound hn'
    nlinarith [Nat.mul_le_mul hs hs]
  apply of_rep (x:=x) (y:=y) (z:=z)
  · rw [← h]
    exact_mod_cast he
  rw [← h]
  exact_mod_cast hi

theorem frames {n : ℕ} (hn : 3 ≤ n) (hd : 91 ≤ n → Classified (delta n)) :
    ∃ f : Frame, f.realizes n (bestSteps n) := by
  rcases le_or_gt n 90 with h|h
  · exact short_frames hn h
  exact large_frame h (hd h)

theorem million_frames {n : ℕ} (hn : 3 ≤ n) (hu : n ≤ 1000000) :
    ∃ f : Frame, f.realizes n (bestSteps n) := by
  apply frames hn
  intro _
  apply classify
  have hh := delta_bound (n:=n) (by omega)
  have hl := (threshold_bounds (n:=n) (by omega)).1
  have hb := (range_steps (n:=n)).2
  by_contra! h
  have ht := Nat.pow_le_pow_left (show 3465 ≤ threshold n+2 by omega) 2
  omega
end Arithmetic

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Pair
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

theorem two_steps : bestSteps 2 = 2 := by
  have hu := (small_steps (n:=2) (by decide) (by decide)).1
  have hl := Arithmetic.range_steps (n:=2)
  have ht := floor_bound (L:=2) (show (2+2)^2+3 < 12*(2:ℕ) by decide)
    (threshold_bounds (n:=2) (by decide)).2
  omega

theorem pair_formula (hs : separated S) (hp : p ≠ q) (he : S = {p,q}) :
    hullArea S=0 ∧ hullLength S=2*dist p q := by
  have hn : S.card = 2 := Finset.card_eq_two.mpr ⟨p,q,hp,he⟩
  obtain ⟨h,g⟩ := regular_exists S
  obtain ⟨ts,c⟩ := panels_exist g hs
  have hh := c.euler g (Finset.card_pos.mp (by omega))
  have hu := rim_length g (by omega)
  have hl : (rim S).length = 2 := by omega
  have ht : ts=[] := List.length_eq_zero_iff.mp (by omega)
  have hh' : ((rim S).map vec).map (fun e => ‖e‖) = (rim S).map (fun _ => dist p q) := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨a,b⟩ hab
    have hd := mem_rim.mp hab
    have h1 := hd.left
    have h2 := hd.right
    have h3 := hd.ne
    rw [he,Finset.mem_insert,Finset.mem_singleton] at h1 h2
    change ‖b-a‖=dist p q
    rw [← dist_eq_norm]
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> first | contradiction | rfl | apply dist_comm
  constructor
  · rw [c.area g,ht]
    simp [surface]
  rw [hullLength,perimeter,hh',List.map_const',hl,List.sum_replicate]
  simp [two_smul,two_mul]

theorem pair_witness : ∃ S : Finset ℂ, S.card=2 ∧ separated S ∧
    objective S=candidate 2 (bestSteps 2)+π := by
  let A : Finset ℂ := {0,2}
  have hne : (0:ℂ) ≠ 2 := by norm_num
  have hs : separated A := by
    intro a ha b hb hab
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | simp
  obtain ⟨h1,h2⟩ := pair_formula hs hne rfl
  refine ⟨A,Finset.card_eq_two.mpr ⟨_,_,hne,rfl⟩,hs,?_⟩
  rw [objective,h1,h2,two_steps,candidate,alpha]
  norm_num
  ring

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Minimum
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

/-- Among separated systems of n centers, the candidate is a minimum.
All minimizers have the claimed perimeter and a tiling or a single contact. -/
def Sharp (n : ℕ) : Prop :=
  IsLeast {v : ℝ | ∃ S : Finset ℂ, S.card=n ∧ separated S ∧ objective S=v}
    (candidate n (bestSteps n)+π) ∧
  ∀ S : Finset ℂ, S.card=n → separated S →
    ((∀ T : Finset ℂ, T.card=n → separated T → objective S ≤ objective T) ↔
      UnitMesh S (bestSteps n)) ∧
    ((∀ T : Finset ℂ, T.card=n → separated T → objective S ≤ objective T) →
     hullLength S=2*(bestSteps n:ℝ) ∧
     ((n=2 ∧ ∃ p q : ℂ, S={p,q} ∧ dist p q=2) ∨ Tiled S))

theorem sharp_of_upper {n : ℕ} (hn : 2 ≤ n)
    (upper : ∃ S : Finset ℂ, S.card=n ∧ separated S ∧
      objective S ≤ candidate n (bestSteps n)+π) : Sharp n := by
  have hh (A : Finset ℂ) (ha : A.card=n) (hs : separated A) :
      candidate n (bestSteps n)+π ≤ objective A ∧
      (objective A=candidate n (bestSteps n)+π ↔ UnitMesh A (bestSteps n)) := by
    have h := all_sites hs (by omega)
    rwa [Claim,ha] at h
  obtain ⟨A,ha,hA,ua⟩ := upper
  refine ⟨⟨⟨A,ha,hA,le_antisymm ua (hh A ha hA).1⟩,?_⟩,?_⟩
  · rintro _ ⟨T,ht,hs,rfl⟩
    exact (hh T ht hs).1
  intro T ht hs
  obtain ⟨lo,hiff⟩ := hh T ht hs
  constructor
  · refine ⟨fun opt => hiff.mp (le_antisymm ((opt _ ha hA).trans ua) lo),?_⟩
    intro hk U hu hU
    rw [hiff.mpr hk]
    exact (hh U hu hU).1
  intro hopt
  have hm := hiff.mp (le_antisymm ((hopt _ ha hA).trans ua) lo)
  have hl : hullLength T = 2*(bestSteps n:ℝ) := by
    obtain ⟨_,_,_,_,i⟩ := hm
    exact i.2.1
  refine ⟨hl,?_⟩
  rcases hn.eq_or_lt with e|e
  · subst e
    obtain ⟨p,q,hp,he⟩ := Finset.card_eq_two.mp ht
    left
    refine ⟨rfl,p,q,he,?_⟩
    rw [two_steps,(pair_formula hs hp he).2] at hl
    norm_num at hl
    linarith
  right
  exact hm.tiles (by rw [ht]; exact step_room e)

theorem sharp_of_frames {n : ℕ} (hn : 2 ≤ n)
    (hf : 3 ≤ n → ∃ f : Frame, f.realizes n (bestSteps n)) : Sharp n := by
  apply sharp_of_upper hn
  rcases hn.eq_or_lt with e|e
  · subst e
    obtain ⟨S,hs,h,hh⟩ := pair_witness
    exact ⟨S,hs,h,hh.le⟩
  obtain ⟨f,h⟩ := hf e
  have hc := h.1
  have hp := h.2.2.2.2.1
  rw [f.perimeter_formula] at hp
  have hk : f.stepsCount=bestSteps n := by
    exact_mod_cast (show (f.stepsCount:ℝ)=bestSteps n by linarith)
  have hu := frame_upper f (by omega) (by rw [hc,hk]; exact step_room e)
  rw [hc,hk] at hu
  exact ⟨f.centers,hc,f.separation,hu⟩

/-- The only external assertion in this version is Dickson's classical
representation theorem, stated explicitly as a hypothesis. -/
theorem sharp_of_dickson (dickson : ∀ d : ℕ, Arithmetic.Classified d)
    (n : ℕ) (hn : 2 ≤ n) : Sharp n :=
  sharp_of_frames hn (fun h => Arithmetic.frames h (fun _ => dickson _))

/-- Unconditional, including attainment for every size in the interval. -/
theorem through_million (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 1000000) : Sharp n :=
  sharp_of_frames hn (fun h => Arithmetic.million_frames h hu)

/-- Explicit verification of the geometric rigidity of the first exception. -/
theorem tiled_121 (S : Finset ℂ) (hs : separated S) (hn : S.card=121)
    (ho : ∀ T : Finset ℂ, T.card=121 → separated T → objective S ≤ objective T) :
    objective S=74+203*√3+π ∧ hullLength S=74 ∧ Tiled S := by
  obtain ⟨a,b⟩ := (through_million 121 (by decide) (by decide)).2 S hn hs
  have eq := (all_121 S hs hn).2.mpr (by simpa only [steps_121] using a.mp ho)
  obtain ⟨h,c⟩ := b ho
  rw [steps_121] at h
  exact ⟨eq,by norm_num at h; exact h,c.resolve_left (by simp)⟩

end GroemerDisks.Plane.Net
end

-- GroemerDisks.Examples
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Explicit checks on two noncollinear examples, with and without a cut. -/
namespace Examples

def eqFace : Face where
  x := π/3
  y := π/3
  z := π/3
  diam := 4/√3
  xy := le_rfl
  yz := le_rfl
  hz := by positivity
  sum := by ring
  hd := by positivity
  short := by rw [sin_pi_div_three];field_simp;norm_num

def cell : Tile := ⟨eqFace,0,false⟩

theorem eqData : eqFace.Equi := by
  have h : eqFace.a=2 := by
    change 4/√3*sin (π/3)=2
    rw [sin_pi_div_three]
    field_simp
    norm_num
  exact ⟨rfl,rfl,rfl,h,h,h⟩

def triangular : Mesh 3 where
  tiles := [cell]
  removed := []
  first := ⟨0,2⟩
  rest := [⟨2,2⟩,⟨4,2⟩]
  r := 0
  paved := by
    have hu : cell.u=0 := by
      change 1-scale*(π/3)=0
      linarith [scale_pi]
    have hv : cell.v=0 := by
      change scale*(π/3)-1=0
      linarith [scale_pi]
    have h := Paved.cell cell
    rw [Tile.word,hu,hv] at h
    simpa [cell,eqData.2.2.2.1,eqData.2.2.2.2.1,eqData.2.2.2.2.2] using h
  cuts := by
    apply Cuts.start
    norm_num [exterior,chain,turnsFrom]
  paired := by
    refine ⟨_,?_,List.Perm.refl _⟩
    change EdgeGroups [(eqFace.a,π/3),(eqFace.b,π/3),(eqFace.c,π/3)]
    have h : π/3 ≤ π/2 := by linarith [pi_pos]
    exact .border (by positivity) h (.border (by positivity) h (.border (by positivity) h .empty))
  peels := .outside (by decide)
  euler := by decide

theorem triangular_sharp : triangular.Sharp 3 ∧ triangular.A+triangular.P=6+√3 := by
  have hs : triangular.Sharp 3 := by
    refine ⟨rfl,rfl,?_,?_⟩
    · norm_num [Mesh.P,Mesh.outline,border,stretchSum,triangular]
    intro a ha
    simp [triangular,faces,cell] at ha
    rw [ha];exact eqData
  have h := (triangular.value_iff 3 (by decide)).2.mpr hs
  exact ⟨hs,by rw [h];norm_num [candidate,alpha];ring⟩

def corner : Face where
  x := π/2
  y := π/4
  z := π/4
  diam := 2*√2
  xy := by linarith [pi_pos]
  yz := le_rfl
  hz := by positivity
  sum := by ring
  hd := by positivity
  short := by rw [sin_pi_div_four];linarith [rt2_sq]

def bent : Mesh 3 where
  tiles := []
  removed := [corner]
  first := ⟨0,2⟩
  rest := [⟨3,2⟩,⟨3/2,2⟩,⟨9/2,2⟩]
  r := 0
  paved := by
    have h := Paved.join (Paved.pair ⟨0,2⟩ le_rfl) (Paved.pair ⟨3/2,2⟩ le_rfl)
    norm_num [Ray.back] at h ⊢
    exact h
  cuts := by
    have h := Cuts.step (x:=9/4) (y:=9/4) (l:=[3/2]) corner le_rfl
      (Cuts.start _ (by norm_num))
    have hy : scale*corner.y=3/4 := by change scale*(π/4)=3/4;linarith [scale_pi]
    have hz : scale*(corner.x-π)= -3/2 := by change scale*(π/2-π)= -3/2;linarith [scale_pi]
    rw [hy, show scale*corner.z=3/4 from hy,hz] at h
    norm_num [exterior,chain,turnsFrom] at h ⊢
    exact .perm h (.cons _ (.swap _ _ _))
  paired := ⟨[],.empty,.refl _⟩
  peels := .outside (by decide)
  euler := by decide

theorem bent_values : bent.A=2 ∧ bent.P=4+2*√2 := by
  have hb : corner.b=2 := by
    change 2*√2*sin (π/4)=2
    rw [sin_pi_div_four]; linarith [rt2_sq]
  have ha : corner.a=2*√2 := by
    change 2*√2*sin (π/2)=_
    rw [sin_pi_div_two,mul_one]
  have hc : corner.c=2 := hb
  norm_num [Mesh.A,Mesh.P,Mesh.outline,faces,areaSum,stretchSum,border,Face.stretch,
    Face.area,bent,ha,hb,hc,show corner.x=π/2 from rfl]
  ring

end Examples

end GroemerDisks
end

-- GroemerDisks.Window
noncomputable section
namespace GroemerDisks
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Second stability window. A cap at two charges one unit of excess to
every occurrence of a long edge, including multiple long sides in a face. -/

def coeff2 (a : ℝ) := min (a^2/4) 2
def loss2 (p : Side) := (p.1^2/4 - coeff2 p.1)*cot p.2
def Face.Q2 (f : Face) := coeff2 f.a*cot f.x + coeff2 f.b*cot f.y + coeff2 f.c*cot f.z

theorem loss2_nonneg {ps : List Side} (h : EdgeGroups ps) : 0 ≤ (ps.map loss2).sum := by
  have hh (a : ℝ) : 0 ≤ a^2/4 - coeff2 a := sub_nonneg.mpr (min_le_left ..)
  induction h with
  | empty => simp
  | @border l x ps hx h _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (mul_nonneg (hh _) (by linarith [cot_ge hx h])) ih
  | @inner l x y ps hx hy h _ ih =>
    simp only [List.map_cons, List.sum_cons, loss2, ← add_assoc, ← mul_add]
    exact add_nonneg (mul_nonneg (hh _) (paired_cot hx hy h)) ih

private theorem count_long {s : ℝ} (h : 2*√2 ≤ s) : coeff2 s=2 :=
  min_eq_right (by nlinarith [rt2_bounds.1,rt2_sq])

theorem Face.big2 (f : Face) (hb : 2*√2 ≤ f.b) : √3+3*alpha ≤ f.Q2 := by
  have hc : cot f.z ≤ coeff2 f.c*cot f.z := by
    apply le_mul_of_one_le_left f.cz.le
    unfold coeff2
    exact le_min (by nlinarith [f.c2]) (by norm_num)
  have hp := cot_lower f.hz f.xpos f.ypos (by linarith [f.sum]) 1.5
  have hs : (1.3:ℝ) ≤ (2-1.5*cos f.z)/sin f.z := by
    rw [le_div_iff₀ f.sz]
    by_contra! hh
    have ht : (2:ℝ) < 1.3*sin f.z+1.5*cos f.z := by linarith
    have hk : 4 < (1.3*sin f.z+1.5*cos f.z)^2 := by nlinarith
    linarith [sin_sq_add_cos_sq f.z,sq_nonneg (1.3*cos f.z-1.5*sin f.z)]
  rw [Q2,count_long (hb.trans f.ba),count_long hb]
  unfold alpha
  linarith [rt3_bounds.1]

theorem Face.big1 (f : Face) (ha : 2*√2 ≤ f.a) : 2 ≤ f.Q2 := by
  have hl (v u : ℝ) (h : 2 ≤ v) (ht : 0 < cot u) : cot u ≤ coeff2 v*cot u :=
    le_mul_of_one_le_left ht.le (le_min (by nlinarith) (by norm_num))
  have hp := cot_lower f.xpos f.ypos f.hz f.sum 0
  rw [zero_mul,sub_zero] at hp
  have h : 2 ≤ 2/sin f.x := by rw [le_div_iff₀ f.sx]; linarith [sin_le_one f.x]
  rw [Q2,count_long ha]
  linarith [hl f.b f.y f.b2 f.cy,hl f.c f.z f.c2 f.cz]

theorem Face.small2 (f : Face) (ha : f.a < 2*√2) : √3 ≤ f.Q2 := by
  have h : f.a^2/4 < 2 := by nlinarith [f.a2,rt2_sq]
  have hb : f.b^2/4 < 2 := by nlinarith [f.ba,f.b2]
  have hc : f.c^2/4 < 2 := by nlinarith [f.cb,f.c2]
  have hx : f.x ≤ π/2 := by
    by_contra! he
    have hn := cos_nonpos_of_pi_div_two_le_of_le he.le (by linarith [f.xpi,pi_pos])
    have hk := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*f.b*f.c from mul_nonneg (by linarith [f.b2]) (by linarith [f.c2])) hn
    nlinarith [f.coslaw, f.c2, f.b2]
  unfold Q2 coeff2
  rw [min_eq_left h.le,min_eq_left hb.le,min_eq_left hc.le,f.uncapped_area]
  linarith [(f.shape_cost hx).2.1]

theorem Tile.flag2 (a : Tile) : √3+alpha*(flagged a.word:ℝ) ≤ a.f.Q2 := by
  rw [a.flag_total,Nat.cast_add,Nat.cast_add]
  by_cases hb : 2*√2 ≤ a.f.b
  · have hf (l : ℝ) : (flag l:ℝ) ≤ 1 := by unfold flag; split <;> norm_num
    have hi : (flag a.f.a:ℝ)+flag a.f.b+flag a.f.c ≤ 3 := by
      linarith [hf a.f.a,hf a.f.b,hf a.f.c]
    linarith [a.f.big2 hb,mul_le_mul_of_nonneg_left hi alpha_pos.le]
  have hc : ¬2*√2 ≤ a.f.c := fun h => hb (h.trans a.f.cb)
  simp only [flag,ite_eq_right hb,ite_eq_right hc,Nat.cast_zero,add_zero]
  split
  · rename_i ha
    rw [Nat.cast_one,alpha]; linarith [a.f.big1 ha]
  rw [Nat.cast_zero,mul_zero,add_zero]
  exact a.f.small2 (lt_of_not_ge (by assumption))

theorem flags2_bound (fs : List Tile) (h : Paired (faces fs)) :
    alpha*(flags fs:ℝ) ≤ spent (faces fs) := by
  obtain ⟨ps,hp,he⟩ := h
  have hl := loss2_nonneg hp
  rw [← (he.map loss2).sum_eq] at hl
  suffices hi : alpha*(flags fs:ℝ) + (((faces fs).flatMap Face.sides).map loss2).sum ≤
      spent (faces fs) by linarith
  clear hp he hl
  induction fs with
  | nil => simp [flags,spent,areaSum,faces]
  | cons a fs ih =>
    have hg : (a.f.sides.map loss2).sum = a.f.area-a.f.Q2 := by
      simp only [Face.sides,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,loss2,Face.Q2]
      linarith [a.f.uncapped_area]
    simp only [flags,spent,faces,List.map_cons,List.sum_cons,Nat.cast_add,areaSum,
      List.length_cons,Nat.cast_one,List.flatMap_cons,List.map_append,List.sum_append,hg] at ih ⊢
    linarith [a.flag2]

namespace Mesh
variable {n : ℕ} (m : Mesh n)

/-- Excess above the reference cost at the actual trimmed step count. -/
def over := m.A+m.P-candidate n m.b

theorem cost_flags :
    alpha*(flags m.tiles:ℝ)+(m.outline-2*m.b) ≤ m.over := by
  have heul : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,Mesh.b]
    exact_mod_cast m.euler
  have hi := flags2_bound _ m.paired
  have hj := m.cuts.account.1
  have hk := mul_nonneg (show 0 ≤ 2*(2-√3) by linarith [rt3_bounds.2])
    (debt_nonneg (exterior m.first m.rest))
  unfold spent alpha at hi
  unfold over A P candidate alpha
  linarith [congrArg (fun x => x*√3) heul]

theorem no_long (h : m.over < 2*alpha) :
    (∀ r ∈ m.first::m.rest, r.len < 2*√2) ∧
    (∀ f ∈ faces m.tiles, f.a < 2*√2) := by
  have hs := m.cost_flags
  have hp : 2*(m.b:ℝ) ≤ m.outline := (border_min m.paved.lengths).1
  have h2 : ∀ r ∈ m.first::m.rest, r.len < 2*√2 := by
    intro a ha
    have hb : m.outline < 2*(m.b:ℝ)+2*alpha := by
      linarith [mul_nonneg alpha_pos.le (Nat.cast_nonneg (α:=ℝ) (flags m.tiles))]
    unfold outline b at hb
    have hh := m.paved.lengths
    generalize m.first::m.rest=w at ha hb hh
    obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
    have hl := (border_min (w:=u) (fun b ht => hh b (List.mem_append_left _ ht))).1
    have hr := (border_min (w:=v) (fun b ht =>
      hh b (List.mem_append_right _ (List.mem_cons_of_mem _ ht)))).1
    simp only [alpha,border,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
      List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one] at hl hr hb
    linarith [rt2_bounds.1,rt3_bounds.1]
  have hs0 : flagged (m.first::m.rest)=0 := by
    unfold flagged
    apply List.sum_eq_zero
    intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    exact ite_eq_right (not_le.mpr (h2 a ha))
  have hv := m.paved.flag_parity
  rw [hs0] at hv
  have h3 : (flags m.tiles:ℝ) < 2 := by
    apply lt_of_mul_lt_mul_left _ alpha_pos.le
    linarith
  have h4 : flags m.tiles < 2 := by exact_mod_cast h3
  have hz : flags m.tiles = 0 := by omega
  refine ⟨h2,?_⟩
  intro f hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  exact flags_zero hz a ha

def OrdinaryStar := m.r=1 → m.b+1=threshold n → 3*alpha ≤ m.over

theorem second_window (hn : 2 ≤ n) (ho : ¬Exceptional n (threshold n))
    (hx : Exceptional n (threshold n+1)) (hs : m.OrdinaryStar)
    (h : m.excess < 2*alpha) :
    m.b=threshold n ∧ m.error < 1 ∧
    (∀ r ∈ m.first::m.rest, r.len < 2*√2) ∧
    (∀ f ∈ faces m.tiles, f.a < 2*√2) := by
  rw [excess,bestSteps,ite_eq_right ho] at h
  have hk : threshold n ≤ m.b+m.r := floor_bound (threshold_bounds hn).1
    (isoperimetric (peel_bounds m.peels).1)
  have hd : (m.b:ℝ)+2*m.error < (threshold n:ℝ)+2 := by
    apply lt_of_mul_lt_mul_left _ alpha_pos.le
    have hi := m.basic.1
    unfold candidate at hi h
    linarith
  have hr := m.error_lower
  have hi : m.b+2*m.r < threshold n+2 := by
    have hh : (m.b:ℝ)+2*(m.r:ℝ) < (threshold n:ℝ)+2 := by linarith
    exact_mod_cast hh
  have hl : threshold n ≤ m.b := by
    by_contra! hh
    have ht := hs (by omega) (by omega)
    rw [show threshold n=m.b+1 by omega] at h
    simp only [over,candidate,Nat.cast_add,Nat.cast_one] at ht h
    linarith
  have he : m.error < 1 := by
    have hl' : (threshold n:ℝ) ≤ m.b := by exact_mod_cast hl
    linarith
  have hb : m.b=threshold n := by
    by_contra hh
    have hn1 : ¬Exceptional n m.b := (repr_bound m.euler (round_small m.paved he)).2
    rw [show m.b=threshold n+1 by omega] at hn1
    exact hn1 hx
  exact ⟨hb,he,m.no_long (by rwa [over,hb])⟩
end Mesh

end GroemerDisks
end

-- GroemerDisks.Prices
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 3000000

/-! A sharp double charge for the smallest angle. The comparison
triangle has equal base angles z and longest angle π-2z. -/

private theorem angle_product (x y z : ℝ) (hs : x+y+z=π) :
    sin x*sin y - sin (2*z)*sin z = sin (y-z)*sin (y+2*z) := by
  have ht (a b : ℝ) : 2*(sin a*sin b)=cos (a-b)-cos (a+b) := by
    rw [cos_sub,cos_add]; ring
  rw [show x=π-(y+z) by linarith,sin_pi_sub]
  have h := ht (y+z) y
  have h' := ht (2*z) z
  have h'' := ht (y-z) (y+2*z)
  rw [show y+z-y=z by ring,show y+z+y=2*y+z by ring] at h
  rw [show 2*z-z=z by ring,show 2*z+z=3*z by ring] at h'
  rw [show y-z-(y+2*z)=-(3*z) by ring, cos_neg,
    show y-z+(y+2*z)=2*y+z by ring] at h''
  linarith

private theorem angle_mix (x y z : ℝ) (hs : x+y+z=π)
    (sx : 0 < sin x) (_sy : 0 < sin y) (sz : 0 < sin z)
    (st : 0 < sin (2*z)) :
    q*cot x+(sin y)^2/(sin z)^2*cot y+cot z -
      (q*cot (π-2*z)+2*cot z) =
    sin (y-z)*(q*sin z^2-cos x*sin x*sin (2*z))/(sin z^2*sin x*sin (2*z)) := by
  have h1 : cos x*sin (2*z) + sin x*cos (2*z) = sin (y-z) := by
    rw [add_comm,← sin_add,show x+2*z=π-(y-z) by linarith,sin_pi_sub]
  have h2 : sin y*cos y-sin z*cos z= -cos x*sin (y-z) := by
    rw [show x=π-(y+z) by linarith,cos_pi_sub,cos_add,sin_sub]
    linear_combination -(sin y*cos y) * sin_sq_add_cos_sq z +
      (sin z*cos z) * sin_sq_add_cos_sq y
  simp only [cot_eq_cos_div_sin,cos_pi_sub,sin_pi_sub]
  field_simp
  linear_combination q*sin z^2*h1 + sin x*sin (2*z)*h2

private theorem double_cap {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x+y+z=π) (hl : z ≤ π/3) :
    √3+2*β*(π/3-z) < q*cot x + q*cot y + cot z := by
  have hp := pi_pos
  have sz := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have cz := cos_pos_of_mem_Ioo (x:=z) ⟨by linarith,by linarith⟩
  have h1 : z ≤ cot x + cot y := by
    have h := cot_lower hz hx hy (by linarith) 2
    norm_num at h
    have hm := le_tan (x:=z/2) (by linarith) (by linarith)
    rw [tan_eq_sin_div_cos,le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)] at hm
    have he : z*sin z ≤ 2-2*cos z := by
      have h2 := mul_le_mul_of_nonneg_right hm
        (sin_pos_of_pos_of_lt_pi (show 0 < z/2 by linarith) (by linarith)).le
      have h3 := sin_sq_eq_half_sub (z/2)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h3
      rw [show sin z = 2*sin (z/2)*cos (z/2) by rw [← sin_two_mul, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]]
      linarith
    exact le_trans ((le_div_iff₀ sz).mpr he) h
  have h2 : 1/z-z/2 ≤ cot z := by
    rw [cot_eq_cos_div_sin]
    have ht := div_le_div_of_nonneg_left cz.le sz (sin_le hz.le)
    refine le_trans ?_ ht
    field_simp
    nlinarith [one_sub_sq_div_two_le_cos (x:=z)]
  have h3 : 2.81 < 1/z+2*z := by
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ hz]
    nlinarith [sq_nonneg (z-0.7025)]
  have h4 := mul_le_mul_of_nonneg_left h1 (by linarith [q_bounds.1] : 0 ≤ q)
  unfold q at *
  linarith [rt3_bounds.1,beta_pi,mul_lt_mul_of_pos_right beta_bounds.1 hz]

namespace Face
variable (f : Face)
private theorem sin_lower : sin f.z^2*f.diam^2 ≥ 4 := by
  have h := f.short
  nlinarith [sq_nonneg (f.diam*sin f.z-2)]

private theorem single_cmp (h : f.b^2/4 < q) :
    sin f.y^2 < q*sin f.z^2 := by
  apply lt_of_mul_lt_mul_right _ (sq_nonneg f.diam)
  unfold b at h
  linarith [mul_le_mul_of_nonneg_left f.sin_lower (by linarith [q_bounds.1] : 0 ≤ q)]

private theorem small_acute (h : f.a^2/4 < q) :
    √3+2*β*(π/3-f.z) ≤ f.Q ∧ (f.Q ≤ √3+2*β*(π/3-f.z) → f.Equi) := by
  have hp := pi_pos
  have hu := f.acute h
  have hs : √3/2 ≤ sin f.x := by
    rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hu.le f.xbig
  have hx : sin f.x^2 < q*sin f.z^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg f.diam)
    unfold a at h
    linarith [mul_le_mul_of_nonneg_left f.sin_lower (by linarith [q_bounds.1] : 0 ≤ q)]
  have hz : π/4 < f.z := by
    by_contra! hle
    have hq : q < 1.5 := by unfold q; linarith [beta_bounds.1]
    have hl := sin_le_sin_of_le_of_le_pi_div_two (by linarith [f.hz] : -(π/2) ≤ f.z)
      (by linarith) hle
    rw [sin_pi_div_four] at hl
    have hz2 : sin f.z^2 ≤ 0.5 := by nlinarith [f.sz,rt2_sq]
    have hm := mul_le_mul_of_nonneg_left hz2 (by linarith [q_bounds.1] : 0 ≤ q)
    nlinarith [rt3_bounds.1,rt3_sq]
  have h2 : 2*sin (π-2*f.z) ≤ f.Q := by
    rw [f.uncapped h,area,sin_pi_sub]
    apply le_of_mul_le_mul_right _ f.sz
    have hn := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ f.y-f.z by linarith [f.yz])
      (by linarith [f.sum,f.xpos,f.hz])
    have hn' := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ f.y+2*f.z by linarith [f.hz,f.ypos])
      (by linarith [f.sum,f.xy,f.yz])
    have h3 := angle_product _ _ _ f.sum
    have h4 := mul_nonneg hn hn'
    have h5 := mul_le_mul_of_nonneg_right f.sin_lower (mul_pos f.sx f.sy).le
    unfold b c
    linarith
  have hm := chord (x:=π-2*f.z) (by linarith [f.zsmall]) (by linarith)
  refine ⟨by linarith,fun he => ?_⟩
  have hz' : f.z=π/3 := by
    by_contra hn
    linarith [chord_strict (x:=π-2*f.z) (by linarith [lt_of_le_of_ne f.zsmall hn]) (by linarith)]
  apply (f.acute_large h).2
  rw [hz'] at he
  rw [show f.x=π/3 by linarith [f.sum,f.xy,f.yz]]
  linarith

private theorem bracket (h : f.b^2/4 < q) :
    0 < q*sin f.z^2-cos f.x*sin f.x*sin (2*f.z) := by
  have hp := pi_pos
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < 2*f.z by linarith [f.hz])
    (by linarith [f.zsmall])
  have ht := f.single_cmp h
  rcases le_or_gt (π/2) f.x with hu|hu
  · have hn := cos_nonpos_of_pi_div_two_le_of_le hu (by linarith [f.xpi])
    have h1 := mul_nonpos_of_nonpos_of_nonneg hn f.sx.le
    linarith [sq_nonneg (sin f.y),mul_nonpos_of_nonpos_of_nonneg h1 hs.le]
  have h1 : cos f.x*sin f.x ≤ 0.5 := by nlinarith [sin_sq_add_cos_sq f.x,sq_nonneg (sin f.x-cos f.x)]
  have h2 : √2/2 < sin f.y := by
    rw [← sin_pi_div_four]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) f.yacute.le (by linarith [f.sum,f.yz])
  have h3 : 0.5 < sin f.y^2 := by nlinarith [rt2_sq,rt2_bounds.1]
  linarith [mul_le_mul_of_nonneg_right h1 hs.le,sin_le_one (2*f.z)]

private theorem single_price (ha : q ≤ f.a^2/4) (hb : f.b^2/4 < q) :
    √3+2*β*(π/3-f.z) ≤ f.Q ∧ (f.Q ≤ √3+2*β*(π/3-f.z) → f.RightIso) := by
  have hp := pi_pos
  have ht := sin_pos_of_pos_of_lt_pi (show 0 < 2*f.z by linarith [f.hz])
    (by linarith [f.zsmall])
  have h1 : sin f.y^2/sin f.z^2 ≤ coeff f.b := by
    unfold coeff
    rw [min_eq_left hb.le,div_le_div_iff₀ (by have := f.sz; positivity) (by norm_num)]
    unfold b
    linarith [mul_le_mul_of_nonneg_right f.sin_lower (sq_nonneg (sin f.y))]
  have h2 := mul_le_mul_of_nonneg_right h1 f.cy.le
  have h3 := le_mul_of_one_le_left f.cz.le (coeff_ge f.c2)
  have he : coeff f.a=q := min_eq_right ha
  have hi := angle_mix _ _ _ f.sum f.sx f.sy f.sz ht
  have hn := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ f.y-f.z by linarith [f.yz])
    (by linarith [f.sum,f.xpos,f.hz])
  have h4 := mul_nonneg hn (f.bracket hb).le
  have hd := mul_pos (mul_pos (pow_pos f.sz 2) f.sx) ht
  have h5 := div_nonneg h4 hd.le
  rw [← hi] at h5
  have hh : q*cot (π-2*f.z)+2*cot f.z = (2-β*cos (π-2*f.z))/sin (π-2*f.z) := by
    unfold q
    rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,cos_pi_sub,sin_pi_sub]
    have h := f.sz
    field_simp
    rw [sin_two_mul,cos_two_mul]
    ring
  have hu : √3+2*β*(π/3-f.z)=2+β*(π-2*f.z-π/2) := by linarith [beta_pi]
  have hq : (2-β*cos (π-2*f.z))/sin (π-2*f.z) ≤ f.Q := by
    rw [Q,he]; linarith
  by_cases hz : π-2*f.z=π/2
  · have heq : √3+2*β*(π/3-f.z)=(2-β*cos (π-2*f.z))/sin (π-2*f.z) := by
      rw [hu,hz]; simp
    refine ⟨heq.trans_le hq,fun h => ?_⟩
    have hyz : f.y=f.z := by
      by_contra hr
      have hd' := sin_pos_of_pos_of_lt_pi
        (show 0 < f.y-f.z by linarith [lt_of_le_of_ne f.yz (Ne.symm hr)])
        (by linarith [f.yacute,f.hz])
      have hg := div_pos (mul_pos hd' (f.bracket hb)) hd
      rw [← hi] at hg
      unfold Q at h
      rw [he] at h
      linarith
    apply (f.capped_large ha).2
    rw [show f.x=π/2 by linarith [f.sum]]
    rw [show f.z=π/4 by linarith] at h
    linarith
  have h6 := sharp_tangent (x:=π-2*f.z) (t:=β) (by linarith [beta_bounds.1])
    (by linarith [beta_bounds.2]) ⟨by linarith [f.zsmall],by linarith [f.hz]⟩ hz
  exact ⟨by linarith,fun h => by exfalso;linarith⟩

theorem twice_price :
    √3+2*β*(π/3-f.z) ≤ f.Q ∧ (f.Q = √3+2*β*(π/3-f.z) ↔ f.Equi ∨ f.RightIso) := by
  have hh : √3+2*β*(π/3-f.z) ≤ f.Q ∧
      (f.Q ≤ √3+2*β*(π/3-f.z) → f.Equi ∨ f.RightIso) := by
    rcases lt_or_ge (f.a^2/4) q with h|h
    · exact ⟨(f.small_acute h).1,fun h' => Or.inl ((f.small_acute h).2 h')⟩
    rcases lt_or_ge (f.b^2/4) q with hb|hb
    · exact ⟨(f.single_price h hb).1,fun h' => Or.inr ((f.single_price h hb).2 h')⟩
    have ht := double_cap f.xpos f.ypos f.hz f.sum f.zsmall
    have hv := le_mul_of_one_le_left f.cz.le (coeff_ge f.c2)
    have hq : √3+2*β*(π/3-f.z) < f.Q := by
      rw [Q,show coeff f.a = q from min_eq_right h,show coeff f.b=q from min_eq_right hb]
      linarith
    exact ⟨hq.le,fun h' => False.elim (not_lt.mpr h' hq)⟩
  refine ⟨hh.1,fun h => hh.2 h.le,fun h => ?_⟩
  rw [f.equality_iff.mpr h,dev]
  rcases h with h|h
  · rw [h.1,h.2.2.1]; simp
  rw [h.1,h.2.2.1,max_eq_left (by linarith [pi_pos])]
  ring

end Face

def trimPay (ρ : ℝ) (fs : List Face) := areaSum fs - ρ*stretchSum fs
def radius := (2:ℝ)-√3/2

private theorem one_trim (f : Face) (hx : π/2 ≤ f.x) {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius) :
    0 < f.area-ρ*f.stretch ∧
    (f.area-ρ*f.stretch ≤ 2*alpha → β*(π-f.x) < f.area-ρ*f.stretch) := by
  have hp := pi_pos
  have h := f.detour hx
  have hb : 2*sin f.x ≤ f.area := by
    unfold Face.area
    exact mul_le_mul_of_nonneg_right (by nlinarith [f.b2,f.c2]) f.sx.le
  have hv : ρ ≤ 1.134 := by unfold radius at h2; linarith [rt3_bounds.1]
  have hd : 0.66*sin f.x ≤ f.area-ρ*f.stretch := by
    rcases le_total f.stretch 0 with h'|h'
    · linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ ρ) h',f.sx]
    linarith [mul_le_mul_of_nonneg_right hv h',f.sx]
  refine ⟨by linarith [f.sx],fun ht => ?_⟩
  have hz : π-f.x < π/3 := by
    by_contra! hu
    have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π/2) ≤ π/3) (by linarith) hu
    rw [sin_pi_div_three,sin_pi_sub] at hs
    unfold alpha at ht
    linarith [rt3_bounds.1]
  have hc := strictConcaveOn_sin_Icc.secant_strict_mono (a:=0) (x:=π-f.x) (y:=π/3)
    ⟨le_rfl,hp.le⟩ ⟨by linarith [f.xpi],by linarith⟩ ⟨by linarith,by linarith⟩
    (by linarith [f.xpi]) (by linarith) hz
  rw [sin_zero,sin_pi_div_three,sin_pi_sub,sub_zero,sub_zero,sub_zero,sub_zero] at hc
  have hr : 0.8 < (√3/2)/(π/3) := (lt_div_iff₀ (by linarith)).2 (by linarith [pi_lt_d2,rt3_bounds.1])
  have hu := (lt_div_iff₀ (sub_pos.mpr f.xpi)).mp (hr.trans hc)
  linarith [f.xpi,mul_lt_mul_of_pos_right beta_bounds.2 (sub_pos.mpr f.xpi)]

theorem Cuts.weight {fs l} (h : Cuts fs l) {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius) :
    0 ≤ trimPay ρ fs ∧ (trimPay ρ fs ≤ 2*alpha →
       2*alpha*debt l ≤ trimPay ρ fs ∧ (trimPay ρ fs ≤ 2*alpha*debt l → fs=[])) := by
  induction h with
  | start l h =>
    have hz : debt l = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact max_eq_left (by linarith [h a ha])
    simp [hz,trimPay,areaSum,stretchSum]
  | perm _ hp ih =>
    unfold debt at *
    rw [← (hp.map (fun x => max 0 (-x))).sum_eq]
    exact ih
  | @step fs x y l f hx _ ih =>
    have ht : debt ((x+scale*f.y)::(y+scale*f.z)::(scale*(f.x-π))::l) ≤
        debt (x::y::l)+scale*(π-f.x) := by
      have hd (a b : ℝ) (h : 0 < b) : max 0 (-(a+scale*b)) ≤ max 0 (-a) := by
        exact max_le_max le_rfl (by linarith [mul_pos scale_pos h])
      have hh : max 0 (-(scale*(f.x-π))) = -(scale*(f.x-π)) :=
        max_eq_right (by linarith [mul_pos scale_pos (sub_pos.mpr f.xpi)])
      simp only [debt,List.map_cons,List.sum_cons,hh]
      linarith [hd x f.y f.ypos,hd y f.z f.hz]
    have he : trimPay ρ (f::fs)=trimPay ρ fs+(f.area-ρ*f.stretch) := by
      simp [trimPay,areaSum,stretchSum];ring
    obtain ⟨ha,hb⟩ := one_trim f hx h1 h2
    rw [he]
    refine ⟨by linarith [ih.1],fun hz => ?_⟩
    specialize hb (by linarith [ih.1])
    have hc := (ih.2 (by linarith)).1
    rw [← rate,← alpha] at hb
    have hd := mul_le_mul_of_nonneg_left ht (by linarith [alpha_pos] : 0 ≤ 2*alpha)
    exact ⟨by linarith,fun h => by exfalso; linarith⟩

def target (n b : ℕ) (ρ : ℝ) := 2*√3*((n:ℝ)-1)+(2*ρ-√3)*b
namespace Mesh
variable {n : ℕ} (m : Mesh n)

def faceExcess := areaSum (faces m.tiles)-((faces m.tiles).length:ℝ)*√3
def rimExcess := m.outline-2*(m.b:ℝ)
def mosaic := m.removed=[] ∧ m.outline=2*(m.b:ℝ) ∧
      ∀ f ∈ faces m.tiles, f.Equi ∨ f.RightIso

theorem mosaic_bound (hm : m.mosaic) : 12*n ≤ cap m.b ∧ ¬Exceptional n m.b := by
  obtain ⟨hr,hb,hs⟩ := hm
  have hg : debt (exterior m.first m.rest) ≤ 0 := by
    have ha := m.cuts.account.1
    rw [hr] at ha
    simp only [areaSum,stretchSum,List.map_nil,List.sum_nil,sub_zero] at ha
    apply nonpos_of_mul_nonpos_right ha
    linarith [rt3_bounds.2]
  exact repr_bound m.euler (mosaic_form m.paved hg hb.le
    (fun a ha => hs a.f (List.mem_map_of_mem ha)))

theorem split_cost (ρ : ℝ) :
    m.A+ρ*m.P=target n m.b ρ + m.faceExcess+ρ*m.rimExcess+trimPay ρ m.removed := by
  have he : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,b]
    exact_mod_cast m.euler
  unfold A P faceExcess rimExcess target trimPay
  linarith [congrArg (fun x => x*√3) he]

theorem face_budget :
    2*alpha*m.r ≤ m.faceExcess ∧
    (m.faceExcess ≤ 2*alpha*m.r → ∀ f ∈ faces m.tiles, f.Equi ∨ f.RightIso) := by
  have hp := mul_le_mul_of_nonneg_left (peel_bounds m.peels).2 (by linarith [beta_bounds.1] : 0 ≤ β)
  have he : β*(m.r*(π/3))=2*alpha*m.r := by
    unfold alpha
    linarith [congrArg (fun u => u*(m.r:ℝ)) beta_pi]
  rw [he] at hp
  have h := grouped_area m.paired
  unfold faceExcess
  exact ⟨by linarith, fun ht => face_slack m.paired (by linarith)⟩

/-- The extra hypothesis is only used below the first arithmetic threshold,
at exceptional sizes with b+r=L. It is the first positive layer estimate,
excluding all deleted faces and using unit weight on excess boundary length. -/
def FirstLayer := Exceptional n (threshold n) → m.b < threshold n → m.b+m.r=threshold n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m.r ∧
      2*alpha*(m.r+(k:ℝ)) ≤ m.faceExcess+m.rimExcess ∧
      (m.faceExcess+m.rimExcess ≤ 2*alpha*(m.r+(k:ℝ)) →
        m.outline=2*(m.b:ℝ) ∧ ∀ f ∈ faces m.tiles, f.Equi ∨ f.RightIso)

private theorem weighted_round {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius)
    (h : m.faceExcess+ρ*m.rimExcess+trimPay ρ m.removed ≤ 2*alpha) :
    ¬Exceptional n m.b := by
  have hb : 0 ≤ m.rimExcess := sub_nonneg.mpr (border_min m.paved.lengths).1
  have hf := grouped_area m.paired
  have he : β*errSum (faces m.tiles) ≤ m.faceExcess := by unfold faceExcess; linarith
  have hr := le_mul_of_one_le_left hb h1
  have hp := m.face_budget.1
  have ha := alpha_pos
  have hu := m.cuts.weight h1 h2
  have hc := hu.2 (by linarith [mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) m.r)])
  have ht : 2*alpha*scale=β := rate
  rcases lt_or_ge m.error 1 with hx|hx
  · exact (repr_bound m.euler (round_small m.paved hx)).2
  have hq := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 2*alpha)
  unfold error at hq
  rw [← ht] at he
  refine (m.mosaic_bound ⟨hc.2 (by linarith [hc.1]),?_,?_⟩).2
  · have : m.rimExcess=0 := by linarith [hc.1]
    exact sub_eq_zero.mp this
  apply face_slack m.paired
  unfold faceExcess at he h
  rw [← ht]
  linarith [hc.1]

theorem weighted_steps (hn : 2 ≤ n) (hl : m.FirstLayer)
    {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius)
    (h : m.A+ρ*m.P ≤ target n (bestSteps n) ρ) : bestSteps n ≤ m.b := by
  by_contra! hlt
  have hp : bestSteps n ≤ threshold n + 1 := by unfold bestSteps; split <;> omega
  have hv := (threshold_bounds hn).1
  have hk : threshold n ≤ m.b+m.r := floor_bound hv (isoperimetric (peel_bounds m.peels).1)
  have hr : 0 ≤ m.rimExcess := sub_nonneg.mpr (border_min m.paved.lengths).1
  have hm := le_mul_of_one_le_left hr h1
  have hh := m.cuts.weight h1 h2
  have hh0 := hh.1
  have ha := alpha_pos
  have hs : m.faceExcess+ρ*m.rimExcess+trimPay ρ m.removed ≤
      2*alpha*((bestSteps n:ℝ)-m.b) := by
    have he : 2*ρ-√3 ≤ 2*alpha := by unfold radius at h2; unfold alpha; linarith
    have hg := mul_le_mul_of_nonneg_right he
      (sub_nonneg.mpr (show (m.b:ℝ) ≤ bestSteps n by exact_mod_cast hlt.le))
    rw [m.split_cost] at h
    unfold target at h
    linarith
  rcases le_or_gt (bestSteps n) (m.b+m.r) with hc|hc
  · have hx : (bestSteps n:ℝ) ≤ m.b+(m.r:ℝ) := by exact_mod_cast hc
    have hi := mul_le_mul_of_nonneg_left hx ha.le
    have hf := m.face_budget
    have hz : trimPay ρ m.removed ≤ 0 := by linarith [hf.1]
    have ht := hh.2 (by linarith)
    have hd := mul_nonneg ha.le (debt_nonneg (exterior m.first m.rest))
    have hz' : m.rimExcess=0 := by linarith [hf.1]
    have hq := m.mosaic_bound ⟨ht.2 (by linarith),sub_eq_zero.mp hz',hf.2 (by linarith)⟩
    have hy := floor_bound hv hq.1
    unfold bestSteps at hlt
    split at hlt
    · rename_i hex
      exact hq.2 (by rwa [show m.b=threshold n by omega])
    omega
  have ht : m.b+m.r=threshold n := by omega
  have hy : Exceptional n (threshold n) := by
    by_contra hn'
    rw [bestSteps,ite_eq_right hn'] at hc
    omega
  have he : bestSteps n=threshold n+1 := by rw [bestSteps,ite_eq_left hy]
  have hj : (bestSteps n:ℝ)-m.b=(m.r:ℝ)+1 := by
    have hz : (bestSteps n:ℝ) = (m.b:ℝ)+m.r+1 := by exact_mod_cast (show bestSteps n=m.b+m.r+1 by omega)
    linarith
  rw [hj] at hs
  rcases lt_or_ge m.b (threshold n) with hb|hb
  · obtain ⟨k,hk1,_,hpay,htie⟩ := hl hy hb ht
    have hkv : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have hku := mul_le_mul_of_nonneg_left hkv ha.le
    have hz : trimPay ρ m.removed ≤ 0 := by linarith
    have hd := mul_nonneg ha.le (debt_nonneg (exterior m.first m.rest))
    have ht' := (hh.2 (by linarith)).2 (by linarith)
    exact (not_le_of_gt hb) (floor_bound hv (m.mosaic_bound ⟨ht',htie (by linarith)⟩).1)
  rw [show m.r=0 by omega,Nat.cast_zero] at hs
  apply m.weighted_round h1 h2 (by linarith)
  rwa [show m.b=threshold n by omega]

theorem weighted (hn : 2 ≤ n) (hl : m.FirstLayer)
    {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius) :
    target n (bestSteps n) ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=target n (bestSteps n) ρ ↔ m.Sharp (bestSteps n)) := by
  have hback (h : m.Sharp (bestSteps n)) : m.A+ρ*m.P=target n (bestSteps n) ρ := by
    have hx := (certificate_theorem hn m).2.mpr h
    unfold candidate alpha at hx
    unfold target
    linarith [congrArg (fun t => (ρ-1)*t) h.2.2.1]
  rcases le_or_gt (m.A+ρ*m.P) (target n (bestSteps n) ρ) with h|h
  · have hb := m.weighted_steps hn hl h1 h2 h
    have hv := mul_le_mul_of_nonneg_left (show (bestSteps n:ℝ) ≤ m.b by exact_mod_cast hb)
      (show 0 ≤ 2*ρ-√3 by linarith [rt3_bounds.2])
    have hr : 0 ≤ m.rimExcess := sub_nonneg.mpr (border_min m.paved.lengths).1
    have ht := m.cuts.weight h1 h2
    have hf : 0 ≤ m.faceExcess := le_trans
      (mul_nonneg (by linarith [alpha_pos]) (Nat.cast_nonneg m.r)) m.face_budget.1
    have hu := le_mul_of_one_le_left hr h1
    rw [m.split_cost] at h
    unfold target at h
    have hz : trimPay ρ m.removed ≤ 0 := by linarith
    have hd := mul_nonneg alpha_pos.le (debt_nonneg (exterior m.first m.rest))
    have he := (ht.2 (by linarith [alpha_pos])).2 (by linarith)
    have hh : m.Sharp (bestSteps n) := by
      apply (certificate_theorem hn m).2.mp
      refine le_antisymm ?_ (certificate_theorem hn m).1
      have hw := m.split_cost 1
      have hm : trimPay 1 m.removed=0 := by simp [he,trimPay,areaSum,stretchSum]
      have hs : m.b=bestSteps n := by
        by_contra hn'
        have hl' : (bestSteps n:ℝ) < m.b := by exact_mod_cast (lt_of_le_of_ne hb (Ne.symm hn'))
        linarith [mul_lt_mul_of_pos_left hl' (show 0 < 2*ρ-√3 by linarith [rt3_bounds.2]),ht.1]
      unfold target at hw
      rw [hs,hm] at hw
      unfold candidate alpha
      linarith [ht.1]
    exact ⟨(hback hh).ge, fun _ => hh, hback⟩
  exact ⟨h.le,fun he => False.elim (h.ne' he),hback⟩

theorem ordinary_weighted (hn : 2 ≤ n) (ho : ¬Exceptional n (threshold n))
    {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ radius) :
    target n (bestSteps n) ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=target n (bestSteps n) ρ ↔ m.Sharp (bestSteps n)) :=
  m.weighted hn (fun h => False.elim (ho h)) h1 h2

end Mesh
end GroemerDisks
end

-- GroemerDisks.Notch
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 3000000

/-- The radius where a deleted lattice corner ties the Groemer value. -/
def critical : ℝ := (1+√3)/2

theorem crit_range : 1 < critical ∧ critical < 1.37 := by
  unfold critical
  constructor <;> linarith [rt3_bounds.1,rt3_bounds.2]

namespace Notch

def profile (v : ℝ) := 2*sin v - 4*critical*(1-cos (v/2))

theorem at_third : profile (π/3) = 1 := by
  unfold profile critical
  rw [show π/3/2=π/6 by ring,sin_pi_div_three,cos_pi_div_six]
  linarith [rt3_sq]

theorem at_half : 0.399 < profile (π/2) := by
  unfold profile critical
  rw [show π/2/2=π/4 by ring,sin_pi_div_two,cos_pi_div_four]
  have ht : (√3 : ℝ) < 1.7321 := by nlinarith [rt3_sq,rt3_bounds.1]
  have hs : (1.4142 : ℝ) < √2 := by nlinarith [rt2_sq,rt2_bounds.1]
  nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < (1:ℝ)+√3 by positivity)]

theorem chord {x y a b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/2)
    (hy : 0 ≤ y) (hy' : y ≤ π/2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=1) : a*profile x+b*profile y ≤ profile (a*x+b*y) := by
  have hp := pi_pos
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show x ∈ Set.Icc (0:ℝ) π from ⟨hx,by linarith⟩)
    (show y ∈ Set.Icc (0:ℝ) π from ⟨hy,by linarith⟩) ha hb hs
  have h' := strictConcaveOn_cos_Icc.concaveOn.2
    (show x/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
    (show y/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩) ha hb hs
  simp only [smul_eq_mul] at h h'
  rw [show a*(x/2)+b*(y/2)=(a*x+b*y)/2 by ring] at h'
  unfold profile
  linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ critical by linarith [crit_range.1]),
    congrArg (fun t => critical*t) hs]

theorem rescale (v : ℝ) : scale*v*(π/3) = v := by
  linarith [congrArg (fun t => v*t) scale_pi]

theorem first_chord {v : ℝ} (hv : 0 ≤ v) (hu : scale*v ≤ 1) :
    scale*v ≤ profile v := by
  have hp := pi_pos
  have h := chord (x:=0) le_rfl (by linarith) (y:=π/3) (by linarith)
    (by linarith) (sub_nonneg.mpr hu) (mul_nonneg scale_pos.le hv) (by ring)
  rw [mul_zero,zero_add,rescale,at_third,show profile 0 = 0 by simp [profile]] at h
  linarith

theorem second_chord {v : ℝ} (hu : 1 ≤ scale*v) (hv : scale*v ≤ 1.5) :
    0.399 < profile v ∧ 1-1.202*(scale*v-1) ≤ profile v := by
  have hp := pi_pos
  have ht := chord (x:=π/3) (by linarith) (by linarith) (y:=π/2) (by linarith) le_rfl
    (show 0 ≤ 3-2*(scale*v) by linarith) (show 0 ≤ 2*(scale*v-1) by linarith) (by ring)
  rw [at_third,show (3-2*(scale*v))*(π/3)+2*(scale*v-1)*(π/2) = v by linarith [rescale v]] at ht
  have hl := mul_le_mul_of_nonneg_left at_half.le (show 0 ≤ 2*(scale*v-1) by linarith)
  refine ⟨?_,by linarith⟩
  rcases hv.eq_or_lt with he | h
  · rw [he] at ht; linarith [at_half]
  linarith

end Notch
namespace Face
open Notch
variable (f : Face)

def span := scale*(π-f.x)
def charge := f.area-critical*f.stretch
def factor := f.b*f.c/4

theorem span_pos : 0 < f.span := mul_pos scale_pos (sub_pos.mpr f.xpi)

theorem span_max (hx : π/2 ≤ f.x) : f.span ≤ 1.5 := by
  unfold span
  linarith [mul_le_mul_of_nonneg_left hx scale_pos.le,scale_pi]

theorem factor_ge : 1 ≤ f.factor := by
  unfold factor
  nlinarith [f.b2,f.c2]

theorem base (_hx : π/2 ≤ f.x) :
    (f.b+f.c)*cos ((π-f.x)/2) ≤ f.a := by
  have he : f.a^2 - ((f.b+f.c)*cos ((π-f.x)/2))^2 =
      (f.b-f.c)^2*(1-cos (π-f.x))/2 := by
    rw [mul_pow,cos_sq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),cos_pi_sub]
    linear_combination f.coslaw
  have hp := mul_nonneg (sq_nonneg (f.b-f.c)) (sub_nonneg.mpr (cos_le_one (π-f.x)))
  by_contra! hg
  nlinarith [f.a2]

theorem base2 (hx : π/2 ≤ f.x) : 2*√2 ≤ f.a := by
  have h := cos_le_cos_of_nonneg_of_le_pi (x:=(π-f.x)/2) (y:=π/4)
    (by linarith [f.xpi]) (by linarith [pi_pos]) (by linarith)
  rw [cos_pi_div_four] at h
  nlinarith [f.base hx,f.b2,f.c2,rt2_bounds.1,
    mul_nonneg (show 0 ≤ f.b+f.c-4 by linarith [f.b2,f.c2])
      (show 0 ≤ cos ((π-f.x)/2) by linarith [rt2_bounds.1])]

theorem base3 (hx : π/2 ≤ f.x) (hu : f.span ≤ 1) : 2*√3 ≤ f.a := by
  unfold span at hu
  have h := cos_le_cos_of_nonneg_of_le_pi (x:=(π-f.x)/2) (y:=π/6)
    (by linarith [f.xpi]) (by linarith [pi_pos])
    (by linarith [rescale (π-f.x),mul_le_mul_of_nonneg_right hu pi_pos.le])
  rw [cos_pi_div_six] at h
  linarith [f.base hx,rt3_bounds.1,
    mul_nonneg (show 0 ≤ f.b+f.c-4 by linarith [f.b2,f.c2])
      (show 0 ≤ cos ((π-f.x)/2) by linarith [rt3_bounds.1])]

theorem sharp_charge (hx : π/2 ≤ f.x) :
    f.factor*profile (π-f.x) ≤ f.charge := by
  have hh : f.stretch ≤ f.b*f.c*(1-cos ((π-f.x)/2)) := by
    unfold stretch
    linarith [f.base hx,mul_nonneg (show 0 ≤ f.b*f.c-(f.b+f.c) by nlinarith [f.b2,f.c2])
      (sub_nonneg.mpr (cos_le_one ((π-f.x)/2)))]
  unfold factor profile charge area
  rw [sin_pi_sub]
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ critical by linarith [crit_range.1])]

theorem price_small (hx : π/2 ≤ f.x) (hu : f.span ≤ 1) :
    f.factor*f.span ≤ f.charge ∧ f.span ≤ f.charge := by
  have h := (mul_le_mul_of_nonneg_left (first_chord (sub_nonneg.mpr f.xpi.le) hu)
    (show 0 ≤ f.factor by linarith [f.factor_ge])).trans (f.sharp_charge hx)
  change f.factor*f.span ≤ f.charge at h
  exact ⟨h,by linarith [mul_le_mul_of_nonneg_right f.factor_ge f.span_pos.le]⟩

theorem price_large (hx : π/2 ≤ f.x) (hu : 1 ≤ f.span) :
    0.399*f.factor < f.charge ∧ 0.399 < f.charge ∧
    1-1.202*(f.span-1) ≤ f.charge ∧
    f.factor*(1-1.202*(f.span-1)) ≤ f.charge := by
  obtain ⟨ha,hb⟩ := second_chord (v:=π-f.x) hu (f.span_max hx)
  have hp : 0 < f.factor := by linarith [f.factor_ge]
  have ht := f.sharp_charge hx
  change 1-1.202*(f.span-1) ≤ profile (π-f.x) at hb
  have hh := mul_lt_mul_of_pos_left ha hp
  refine ⟨by linarith,by linarith [f.factor_ge],?_,(mul_le_mul_of_nonneg_left hb hp.le).trans ht⟩
  linarith [mul_le_mul_of_nonneg_right f.factor_ge (show 0 ≤ profile (π-f.x) by linarith)]

theorem charge_pos (hx : π/2 ≤ f.x) : 0 < f.charge := by
  rcases le_total f.span 1 with h|h
  · exact f.span_pos.trans_le (f.price_small hx h).2
  linarith [(f.price_large hx h).2.1]

/-- A nearly right second deletion with little budget must have two sizeable base angles. -/
theorem growth_floor (hx : π/2 ≤ f.x) (hu : 1 ≤ f.span) (hc : f.charge < 0.436) :
    0.56 ≤ scale*f.z := by
  have h := f.price_large hx hu
  have hs : 1.46 < f.span := by linarith [h.2.2.1]
  have hk : f.factor < 1.1 := by linarith [h.1]
  unfold factor at hk
  have hb : f.b < 2.2 := by nlinarith [f.c2,f.b2]
  by_contra! hz
  have hz' : f.z < 0.59 := by
    linarith [rescale f.z,mul_lt_mul_of_pos_right hz pi_pos,pi_lt_d2]
  have hy : π/4 ≤ f.y := by
    unfold span at hs
    have ht := mul_lt_mul_of_pos_right hs pi_pos
    linarith [rescale (π-f.x),f.sum,pi_pos,mul_lt_mul_of_pos_right hz pi_pos,rescale f.z]
  have hsin := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos] : -(π/2) ≤ π/4) f.yacute.le hy
  rw [sin_pi_div_four] at hsin
  have hby := mul_le_mul_of_nonneg_left (show 0.707 ≤ sin f.y by linarith [rt2_bounds.1]) f.hd.le
  have hcz := mul_le_mul_of_nonneg_left (show sin f.z ≤ 0.59 by linarith [sin_le f.hz.le]) f.hd.le
  unfold b at hb
  linarith [f.short]

theorem leg_cost {t : Face} (hl : t.a=f.b ∨ t.a=f.c) : t.a/2 ≤ f.factor := by
  unfold factor
  rcases hl with h|h <;> rw [h] <;> nlinarith [f.c2,f.b2]

end Face

namespace Notch
def wide (fs : List Face) := ∀ t ∈ fs, π/2 ≤ t.x
def bill (fs : List Face) := (fs.map Face.charge).sum
def widths (fs : List Face) := (fs.map Face.span).sum

theorem cost_eq (fs : List Face) : trimPay critical fs = bill fs := by
  induction fs with
  | nil => simp [trimPay,areaSum,stretchSum,bill]
  | cons f fs ih =>
    simp only [trimPay,areaSum,stretchSum,bill,List.map_cons,List.sum_cons,Face.charge] at *
    linarith

theorem budget {fs : List Face} (hw : wide fs) :
    0 ≤ bill fs ∧ (bill fs ≤ 0 → fs=[]) ∧ (bill fs ≤ 0.31 → widths fs ≤ bill fs) ∧
    ∀ t ∈ fs, t.charge ≤ bill fs := by
  induction fs with
  | nil => simp [bill,widths]
  | cons f fs ih =>
    have hx := hw f (List.mem_cons_self)
    obtain ⟨hp,_,hm,ht⟩ := ih (fun t h => hw t (List.mem_cons_of_mem _ h))
    have hf := f.charge_pos hx
    rw [show bill (f::fs)=f.charge+bill fs by simp [bill],
        show widths (f::fs)=f.span+widths fs by simp [widths]]
    refine ⟨by linarith,fun _ => by exfalso; linarith,fun h => ?_,fun t h => ?_⟩
    · have hu : f.span ≤ 1 := by
        by_contra! he
        linarith [(f.price_large hx he.le).2.1]
      exact add_le_add (f.price_small hx hu).2 (hm (by linarith))
    rcases List.mem_cons.mp h with rfl|he
    · linarith
    linarith [ht t he]

/-- 'f' created the exterior gap. 'fs' contains all other deletions.
'g' measures subsequent growth in units of π/3. At the first increase
a leg of f is the edge being erased and one of the base angles is added. -/
structure History (f : Face) (fs : List Face) (g : ℝ) : Prop where
  created : π/2 ≤ f.x
  other : wide fs
  lower : 0 ≤ g
  upper : g ≤ widths fs
  first : 0 < g → ∃ t ∈ fs, (t.a=f.b ∨ t.a=f.c) ∧ scale*t.z ≤ g

/-- The two incident-angle estimates. The second is required only in
the short-edge regime. The input m counts incident triangles. -/
structure Angular (m : ℕ) (u g E : ℝ) : Prop where
  count : 4 ≤ m
  nonneg : 0 ≤ E
  coarse : 4*alpha*((m:ℝ)-3-u+g) ≤ E
  fine : E ≤ 0.601 → 1.21*|(m:ℝ)-3-u+g| ≤ E

private theorem large_impossible {f : Face} {fs : List Face} {g E : ℝ} {m : ℕ}
    (h : History f fs g) (ha : Angular m f.span g E)
    (ht : E+f.charge+bill fs ≤ 1) (hu : 1 < f.span) : False := by
  obtain ⟨hs,_,hw,hh⟩ := budget h.other
  obtain ⟨hf,hc,hl,hf'⟩ := f.price_large h.created hu.le
  have he := ha.nonneg
  have hb := ha.fine (by linarith)
  have hp := h.lower
  have hn : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast ha.count
  have h1 := le_abs_self ((m:ℝ)-3-f.span+g)
  have h2 := neg_le_abs ((m:ℝ)-3-f.span+g)
  have hm : m=4 := by
    by_contra h5
    have h5' : (5:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 5 ≤ m by have := ha.count; omega)
    linarith [f.span_max h.created]
  have hm' : (m:ℝ)=4 := by exact_mod_cast hm
  have hg : 0 < g := by by_contra! hz; linarith
  obtain ⟨t,hmem,hleg,hgrow⟩ := h.first hg
  have htx := h.other t hmem
  have hv := hh t hmem
  have hleg' := f.leg_cost hleg
  rcases le_total t.span 1 with hz|hz
  · have hk : 1.732 < f.factor := by linarith [t.base3 htx hz,rt3_bounds.1]
    have hu' : 1.35 < f.span := by
      by_contra! hu'
      have hi := mul_le_mul_of_nonneg_left (show 0.579 ≤ 1-1.202*(f.span-1) by linarith)
        (show 0 ≤ f.factor by linarith)
      linarith
    have hd := hw (by linarith)
    linarith [h.upper]
  have hk : 1.414 < f.factor := by linarith [t.base2 htx,rt2_bounds.1]
  have ht' : t.charge < 0.436 := by linarith
  have hz' := t.growth_floor htx hz ht'
  linarith [f.span_max h.created,(t.price_large htx hz).2.1]

/-- Rigidity of the unit budget, including the exact angle, the two legs,
the number of remaining triangles at the tip, and absence of other cuts. -/
theorem unit_budget {f : Face} {fs : List Face} {g E : ℝ} {m : ℕ}
    (h : History f fs g) (ha : Angular m f.span g E)
    (ht : E+trimPay critical (f::fs) ≤ 1) :
    E=0 ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2 ∧ g=0 ∧ fs=[] ∧ m=4 ∧
    trimPay critical (f::fs)=1 := by
  have ht' : trimPay critical (f::fs)=f.charge+bill fs := by rw [cost_eq];simp [bill]
  rw [ht'] at ht ⊢
  rcases le_or_gt f.span 1 with hu|hu
  · obtain ⟨hs,hz,_,_⟩ := budget h.other
    obtain ⟨hf,hf'⟩ := f.price_small h.created hu
    have hp := h.lower
    have hn : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast ha.count
    have hl : 1.06*((m:ℝ)-3-f.span+g) ≤ E :=
      (mul_le_mul_of_nonneg_right (show 1.06 ≤ 4*alpha by unfold alpha; linarith [rt3_bounds.2])
        (show 0 ≤ (m:ℝ)-3-f.span+g by linarith)).trans ha.coarse
    have hv : f.span=1 := by linarith
    have hm : (m:ℝ)=4 := by linarith
    have hx : f.x=2*π/3 := by
      have hr := rescale (π-f.x)
      unfold Face.span at hv
      rw [hv] at hr
      linarith
    rw [hv,mul_one] at hf
    have hk : f.factor ≤ 1 := by linarith
    unfold Face.factor at hk
    have hb : f.b=2 := by nlinarith [f.c2,f.b2]
    exact ⟨by linarith,hx,hb,by linarith [f.cb,f.c2],by linarith,hz (by linarith),
      by exact_mod_cast hm,by linarith⟩
  exact (large_impossible h ha (by linarith) hu).elim

end Notch
end GroemerDisks
end

-- GroemerDisks.Sector
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 3000000

namespace Notch

/-- A log of events at one tip after its creation. Other cuts can occur
anywhere in the list, including before the tip was created. -/
inductive Events (f : Face) : List Face → ℝ → Prop where
  | nil : Events f [] 0
  | away {fs g} (t : Face) (prior : Events f fs g) : Events f (t::fs) g
  | touch {fs g} (t : Face) (prior : Events f fs g)
      (leg : g=0 → t.a=f.b ∨ t.a=f.c) {w : ℝ} (base : w=t.y ∨ w=t.z) :
      Events f (t::fs) (g+scale*w)

theorem Events.bounds {f fs g} (h : Events f fs g) :
    0 ≤ g ∧ g ≤ widths fs ∧
    (0 < g → ∃ t ∈ fs, (t.a=f.b ∨ t.a=f.c) ∧ scale*t.z ≤ g) := by
  induction h with
  | nil => simp [widths]
  | @away fs g t _ ih =>
    refine ⟨ih.1,?_,fun hp => ?_⟩
    · rw [show widths (t::fs)=t.span+widths fs by simp [widths]]
      exact ih.2.1.trans (le_add_of_nonneg_left t.span_pos.le)
    obtain ⟨u,hu,hl,hb⟩ := ih.2.2 hp
    exact ⟨u,List.mem_cons_of_mem t hu,hl,hb⟩
  | @touch fs g t _ hl w hw ih =>
    have h1 : t.z ≤ w := by rcases hw with rfl|rfl;exact t.yz;exact le_rfl
    have h2 : w ≤ π-t.x := by rcases hw with rfl|rfl <;> linarith [t.sum,t.ypos,t.hz]
    have hv := mul_le_mul_of_nonneg_left h1 scale_pos.le
    have hp := mul_pos scale_pos (t.hz.trans_le h1)
    have hu : scale*w ≤ t.span := mul_le_mul_of_nonneg_left h2 scale_pos.le
    refine ⟨by linarith [ih.1],?_,fun _ => ?_⟩
    · rw [show widths (t::fs)=t.span+widths fs by simp [widths]]
      linarith [ih.2.1]
    rcases ih.1.eq_or_lt with he|he
    · exact ⟨t,List.mem_cons_self,hl he.symm,by linarith⟩
    obtain ⟨u,hu',hl',hb⟩ := ih.2.2 he
    exact ⟨u,List.mem_cons_of_mem t hu',hl',by linarith⟩

/-- Normalised gap minus π, with the negative sign representing a notch. -/
def Trace (cuts : List Face) (d : ℝ) :=
    0 ≤ d ∨ ∃ f fs g, cuts.Perm (f::fs) ∧ Events f fs g ∧ d=g-f.span

/-- Valence and the two geometric estimates on the retained triangles only. -/
structure Fan (cuts : List Face) (E : ℝ) (m : ℕ) (d : ℝ) : Prop where
  count : 4 ≤ m
  trace : Trace cuts d
  coarse : 4*alpha*((m:ℝ)-3+d) ≤ E
  fine : E ≤ 0.601 → 1.16*(π/3)*|(m:ℝ)-3+d| ≤ E

theorem Fan.rigid {cuts E m d} (h : Fan cuts E m d) (hw : wide cuts)
    (he : 0 ≤ E) (ht : E+trimPay critical cuts ≤ 1) :
    E=0 ∧ m=4 ∧ d= -1 ∧ trimPay critical cuts=1 ∧
    ∃ f, cuts=[f] ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2 := by
  have ha := h.coarse
  have hn : (4:ℝ) ≤ m := by exact_mod_cast h.count
  rcases h.trace with hg|⟨f,fs,g,hp,hs,hg⟩
  · have hb := mul_le_mul_of_nonneg_left (show 1 ≤ (m:ℝ)-3+d by linarith)
      (show 0 ≤ 4*alpha by linarith [alpha_pos])
    rw [cost_eq] at ht
    unfold alpha at ha hb
    exfalso
    linarith [(budget hw).1,rt3_bounds.2]
  have hm : wide (f::fs) := fun t hh => hw t (hp.mem_iff.mpr hh)
  have hh : History f fs g := ⟨hm f List.mem_cons_self,
    fun t hh => hm t (List.mem_cons_of_mem _ hh),hs.bounds.1,hs.bounds.2.1,hs.bounds.2.2⟩
  have hc : Angular m f.span g E := by
    have hi : (m:ℝ)-3-f.span+g=(m:ℝ)-3+d := by linarith
    refine ⟨h.count,he,by rw [hi]; exact ha,fun hx => ?_⟩
    rw [hi]
    exact (mul_le_mul_of_nonneg_right (show 1.21 ≤ 1.16*(π/3) by linarith [pi_gt_d2])
      (abs_nonneg _)).trans (h.fine hx)
  have hb : trimPay critical cuts=trimPay critical (f::fs) := by
    rw [cost_eq,cost_eq]; exact (hp.map Face.charge).sum_eq
  rw [hb] at ht ⊢
  obtain ⟨h0,hx,hb',hc',hg',hf,hm',ht'⟩ := unit_budget hh hc ht
  have hu : f.span=1 := by unfold Face.span;rw [hx];linarith [scale_pi]
  rw [hf] at hp
  exact ⟨h0,hm',by linarith,ht',f,List.perm_singleton.mp hp,hx,hb',hc'⟩

end Notch

theorem Cuts.wide {fs l} (h : Cuts fs l) : Notch.wide fs := by
  induction h with
  | start => simp [Notch.wide]
  | perm _ _ ih => exact ih
  | step f hx _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|hh
    · exact hx
    exact ih t hh

theorem Cuts.positive {fs l} (h : Cuts fs l) {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ 1.41) :
    0 ≤ trimPay ρ fs ∧ (trimPay ρ fs ≤ 0 → fs=[]) := by
  induction h with
  | start => simp [trimPay,areaSum,stretchSum]
  | perm _ _ ih => exact ih
  | @step fs x y l f hx _ ih =>
    have hu : 0 < f.area := by
      unfold Face.area
      exact mul_pos (by nlinarith [f.b2,f.c2]) f.sx
    have hv : 0 < f.area-ρ*f.stretch := by
      rcases le_total 0 f.stretch with hz|hz
      · linarith [mul_le_mul_of_nonneg_right h2 hz,f.detour hx]
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ρ by linarith) hz]
    rw [show trimPay ρ (f::fs) = trimPay ρ fs+(f.area-ρ*f.stretch) by
      simp [trimPay,areaSum,stretchSum];ring]
    exact ⟨by linarith [ih.1],fun _ => by exfalso; linarith [ih.1]⟩

def improved : ℝ := (16-5*√3)/6
def ordinary : ℝ := (8-3*√3)/2

theorem radii : 1 < improved ∧ improved < critical ∧ critical < ordinary ∧ ordinary < 1.41 := by
  unfold improved critical ordinary
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [rt3_bounds.1,rt3_bounds.2]

namespace Mesh
variable {n : ℕ} (m : Mesh n)

def retained (ρ : ℝ) := m.faceExcess+ρ*m.rimExcess

theorem retained_nonneg {ρ : ℝ} (hr : 1 ≤ ρ) :
    0 ≤ m.retained 1 ∧ m.retained 1 ≤ m.retained ρ := by
  have hb : 0 ≤ m.rimExcess := sub_nonneg.mpr (border_min m.paved.lengths).1
  have hf : 0 ≤ m.faceExcess := le_trans
    (mul_nonneg (by linarith [alpha_pos]) (Nat.cast_nonneg m.r)) m.face_budget.1
  unfold retained
  exact ⟨by linarith, add_le_add le_rfl (mul_le_mul_of_nonneg_right hr hb)⟩

/-- Additional plane-geometry hypotheses, separate from the original abstract mesh.
The layer price includes its equality test. The marked-vertex estimate is
needed only one step below the threshold and only at an exceptional size. -/
def LayersPaid := m.b < threshold n →
    4*alpha*((threshold n:ℝ)-m.b) ≤ m.retained 1 ∧
    (m.retained 1 ≤ 4*alpha*((threshold n:ℝ)-m.b) → m.removed=[] → m.mosaic)

def MarkedPaid := Exceptional n (threshold n) → m.b+1=threshold n →
    16*alpha/3 < m.retained 1

def HasFan := Exceptional n (threshold n) → m.b=threshold n →
    m.retained 1+trimPay critical m.removed ≤ 1 →
    ∃ k d, Notch.Fan m.removed (m.retained 1) k d

theorem missing_step (hx : Exceptional n (threshold n)) (hb : m.b=threshold n)
    (hf : m.HasFan) :
    target n (bestSteps n) critical ≤ m.A+critical*m.P ∧
    (m.A+critical*m.P=target n (bestSteps n) critical →
      m.retained critical=0 ∧ ∃ f, m.removed=[f] ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2) := by
  have hp : bestSteps n=m.b+1 := by rw [bestSteps,ite_eq_left hx,hb]
  have ht : target n (bestSteps n) critical = target n m.b critical+1 := by
    rw [hp]; unfold target critical; push_cast;ring
  rw [m.split_cost,ht]
  have hr := m.retained_nonneg crit_range.1.le
  unfold retained at *
  rcases le_or_gt (m.faceExcess+critical*m.rimExcess+trimPay critical m.removed) 1 with hh|hh
  · have hu : m.retained 1+trimPay critical m.removed ≤ 1 := by unfold retained; linarith [hr.2]
    obtain ⟨k,d,hk⟩ := hf hx hb hu
    obtain ⟨h0,_,_,hc,hf'⟩ := hk.rigid m.cuts.wide hr.1 hu
    unfold retained at h0
    exact ⟨by linarith [hr.2], fun _ => ⟨by linarith [hr.2],hf'⟩⟩
  exact ⟨by linarith,fun _ => by exfalso; linarith⟩

private theorem from_units (hn : 2 ≤ n) (hb : m.b ≠ bestSteps n)
    {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ < critical)
    (ht : target n (bestSteps n) critical ≤ m.A+critical*m.P) :
    target n (bestSteps n) ρ < m.A+ρ*m.P := by
  have hu := certificate_theorem hn m
  have hs : candidate n (bestSteps n) < m.A+m.P :=
    lt_of_le_of_ne hu.1 (fun h => hb (hu.2.mp h.symm).1)
  have hi := mul_lt_mul_of_pos_left hs (sub_pos.mpr h2)
  have hj := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h1)
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr crit_range.1.le)
  unfold candidate alpha at hi
  unfold target at hj ⊢
  linarith only [hi,hj]

/-- A single argument for the ordinary and exceptional ranges. -/
theorem interval (hn : 2 ≤ n) (hl : m.LayersPaid) (hm : m.MarkedPaid) (hf : m.HasFan)
    {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ ordinary)
    (h3 : Exceptional n (threshold n) → ρ ≤ improved) :
    target n (bestSteps n) ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=target n (bestSteps n) ρ ↔ m.Sharp (bestSteps n)) := by
  have hback (h : m.Sharp (bestSteps n)) : m.A+ρ*m.P=target n (bestSteps n) ρ := by
    have hx := (certificate_theorem hn m).2.mpr h
    unfold candidate alpha at hx
    unfold target
    linarith [congrArg (fun t => (ρ-1)*t) h.2.2.1]
  rcases le_or_gt (m.A+ρ*m.P) (target n (bestSteps n) ρ) with h|h
  · have ht := m.cuts.positive h1 (h2.trans radii.2.2.2.le)
    have hr := m.retained_nonneg h1
    have hu : m.retained ρ+trimPay ρ m.removed ≤ (2*ρ-√3)*((bestSteps n:ℝ)-m.b) := by
      rw [m.split_cost] at h
      unfold target at h
      unfold retained
      linarith
    have hp : 0 < 2*ρ-√3 := by linarith [rt3_bounds.2]
    have hb : m.b=bestSteps n := by
      rcases lt_trichotomy m.b (bestSteps n) with hg|he|hg
      · exfalso
        have ha := alpha_pos
        have hL : m.b < threshold n := by
          by_contra! hh
          have hx : Exceptional n (threshold n) := by
            by_contra hh'
            rw [bestSteps,ite_eq_right hh'] at hg
            omega
          have hl' : m.b=threshold n := by rw [bestSteps,ite_eq_left hx] at hg; omega
          exact (not_lt_of_ge h) (m.from_units hn hg.ne h1 ((h3 hx).trans_lt radii.2.1)
            (m.missing_step hx hl' hf).1)
        have hs : (2*ρ-√3)*((bestSteps n:ℝ)-m.b) ≤ 4*alpha*((threshold n:ℝ)-m.b) := by
          by_cases hx : Exceptional n (threshold n)
          · have hw : 2*ρ-√3 ≤ 8*alpha/3 := by
              have hq := h3 hx
              unfold improved at hq
              unfold alpha
              linarith
            have hz := mul_le_mul_of_nonneg_right hw
              (sub_nonneg.mpr (show (m.b:ℝ) ≤ bestSteps n by exact_mod_cast hg.le))
            have hv : (bestSteps n:ℝ)=(threshold n:ℝ)+1 := by
              exact_mod_cast (show bestSteps n=threshold n+1 by rw [bestSteps,ite_eq_left hx])
            by_cases hi : m.b+1=threshold n
            · have hj : (m.b:ℝ)+1=(threshold n:ℝ) := by exact_mod_cast hi
              exfalso
              have hk : (bestSteps n:ℝ)-m.b=2 := by linarith
              rw [hk] at hz hu
              linarith [hm hx hi,hr.2,ht.1]
            have hj : (m.b:ℝ)+2 ≤ threshold n := by exact_mod_cast (show m.b+2 ≤ threshold n by omega)
            linarith [mul_le_mul_of_nonneg_left hj ha.le,congrArg (fun x => alpha*x) hv]
          rw [bestSteps,ite_eq_right hx]
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (by exact_mod_cast hL.le))
          unfold ordinary at h2
          unfold alpha
          linarith
        have hh := hl hL
        have hm' := hh.2 (by linarith [ht.1,hr.2]) (ht.2 (by linarith [hh.1,hr.2]))
        exact hL.not_ge (floor_bound (threshold_bounds hn).1 (m.mosaic_bound hm').1)
      · exact he
      have hh : (bestSteps n:ℝ) < m.b := by exact_mod_cast hg
      linarith [hr.1,hr.2,ht.1,mul_neg_of_pos_of_neg hp (sub_neg.mpr hh)]
    rw [hb,sub_self,mul_zero] at hu
    have hv := ht.2 (by linarith [hr.1,hr.2])
    have hw := m.split_cost 1
    have hz : trimPay 1 m.removed=0 := by simp [hv,trimPay,areaSum,stretchSum]
    have hh : m.Sharp (bestSteps n) := by
      apply (certificate_theorem hn m).2.mp
      rw [hb,hz] at hw
      unfold retained at hr hu
      unfold candidate alpha
      unfold target at hw
      linarith [hr.1,hr.2,ht.1]
    exact ⟨(hback hh).ge,fun _ => hh,hback⟩
  exact ⟨h.le,fun he => False.elim (h.ne' he),hback⟩

end Mesh
end GroemerDisks
end

-- GroemerDisks.Corner
noncomputable section
namespace GroemerDisks.Plane.Corner
open Real
set_option maxHeartbeats 3000000

/-- The 122-point frame with a single site removed. Axial coordinates
(i,j) stand for the point (2i+j, sqrt(3) j). -/
def full : Frame := ⟨12,13,9,5,by decide,by decide,by decide,by decide⟩
def points : Finset ℂ := (full.lattice.erase (0,9)).image site
def start := pt 0 10
def rest := [pt 1 8,pt 9 0,pt 12 0,pt 12 8,pt 7 13,pt 0 13,start]
def corners : Set ℂ := {z | z ∈ rest}
def region : Set ℂ := {z | ∃ x y : ℝ, z=pt x y ∧ 0 ≤ x ∧ x ≤ 12 ∧
  0 ≤ y ∧ y ≤ 13 ∧ 9 ≤ x+y ∧ x+y ≤ 20 ∧ 10 ≤ 2*x+y}

theorem size : points.card=121 := by
  have h := full.count
  have hc : full.lattice.card=122 := by
    rw [show full.p=12 from rfl, show full.q=13 from rfl,
      show full.l=9 from rfl, show full.h=5 from rfl] at h
    omega
  have ha : (0,9) ∈ full.lattice := (full.membership _).mpr (by decide)
  rw [points,Finset.card_image_of_injective _ site_inj,Finset.card_erase_of_mem ha,hc]

theorem spacing : separated points := by
  have h : points ⊆ full.centers :=
    Finset.image_mono site (Finset.erase_subset _ _)
  exact fun a ha b hb => full.separation a (h ha) b (h hb)

theorem convex : Convex ℝ region := by
  rintro _ ⟨x,y,rfl,hx,hp,hy,hq,hl,hh,hk⟩ _ ⟨u,v,rfl,hu,hr,hv,hs,ht,hw,hj⟩ a b ha hb he
  refine ⟨_,_,pt_mix _ _ _ _ _ _,add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hu),?_,
    add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hv),?_,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hr hb]
  · linarith [mul_le_mul_of_nonneg_left hq ha,mul_le_mul_of_nonneg_left hs hb]
  · linarith [mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_left ht hb]
  · linarith [mul_le_mul_of_nonneg_left hh ha,mul_le_mul_of_nonneg_left hw hb]
  linarith [mul_le_mul_of_nonneg_left hk ha,mul_le_mul_of_nonneg_left hj hb]

theorem contains : (↑points : Set ℂ) ⊆ region := by
  intro z hz
  obtain ⟨⟨x,y⟩,ha,rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.mem_erase,full.membership] at ha
  change (x,y) ≠ ((0,9) : ℕ × ℕ) ∧ x ≤ 12 ∧ y ≤ 13 ∧ 9 ≤ x+y ∧ x+y+5 ≤ 12+13 at ha
  have hh : 10 ≤ 2*x+y := by
    by_contra! ht
    exact ha.1 (Prod.ext (by simp;omega) (by simp;omega))
  exact ⟨x,y,rfl,by positivity,by exact_mod_cast ha.2.1,by positivity,by exact_mod_cast ha.2.2.1,
    by exact_mod_cast ha.2.2.2.1,by exact_mod_cast (show x+y ≤ 20 by omega),by exact_mod_cast hh⟩

theorem vertices : corners ⊆ (↑points : Set ℂ) := by
  intro z hz
  simp only [corners,Set.mem_ofPred_eq,rest,start,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Finset.mem_image.mpr ⟨(1,8),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  · exact Finset.mem_image.mpr ⟨(9,0),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  · exact Finset.mem_image.mpr ⟨(12,0),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  · exact Finset.mem_image.mpr ⟨(12,8),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  · exact Finset.mem_image.mpr ⟨(7,13),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  · exact Finset.mem_image.mpr ⟨(0,13),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩
  exact Finset.mem_image.mpr ⟨(0,10),by rw [Finset.mem_erase,full.membership];decide,by norm_num [site]⟩

theorem fills : region ⊆ convexHull ℝ corners := by
  have H := convex_convexHull ℝ corners
  have c := subset_convexHull ℝ corners
  have h1 : pt 0 10 ∈ convexHull ℝ corners := c (by simp [corners,rest,start])
  have h2 : pt 1 8 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  have h3 : pt 9 0 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  have h4 : pt 12 0 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  have h5 : pt 12 8 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  have h6 : pt 7 13 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  have h7 : pt 0 13 ∈ convexHull ℝ corners := c (by simp [corners,rest])
  rintro _ ⟨x,y,rfl,hx,hp,hy,hq,hl,hh,hk⟩
  have hu : pt x (min 13 (20-x)) ∈ convexHull ℝ corners := by
    rcases le_total x 7 with h|h
    · rw [min_eq_left (by linarith : 13 ≤ 20-x)]
      exact mix_horizontal H h7 h6 hx h
    rw [min_eq_right (by linarith : 20-x ≤ 13)]
    exact mix_diagonal H h6 h5 h hp (by ring) (by ring)
  have hy' : y ≤ min 13 (20-x) := le_min hq (by linarith)
  rcases le_total x 1 with h|h
  · have hlow := H h1 h2 (sub_nonneg.mpr h) hx (by ring)
    rw [pt_mix,show (1-x)*0+x*1=x by ring] at hlow
    exact mix_vertical H hlow hu (by linarith) hy'
  rcases le_total x 9 with h'|h'
  · have hlow : pt x (9-x) ∈ convexHull ℝ corners :=
      mix_diagonal H h2 h3 h h' (by ring) (by ring)
    exact mix_vertical H hlow hu (by linarith) hy'
  exact mix_vertical H (mix_horizontal H h3 h4 h' hp) hu hy hy'

theorem hull :
    convexHull ℝ (↑points : Set ℂ)=region ∧ convexHull ℝ corners=region := by
  have h1 := convexHull_min contains convex
  have h2 := convexHull_mono (𝕜:=ℝ) vertices
  exact ⟨Set.Subset.antisymm h1 (fills.trans h2),
    Set.Subset.antisymm (h2.trans h1) fills⟩

theorem area : shoelace start rest/2=205*√3 := by
  simp only [shoelace,start,rest,det,pt]
  ring

theorem boundary : perimeter (steps start rest)=68+2*√3 := by
  have length (x y u v r : ℝ) (hr : 0 ≤ r)
      (he : (x-u)^2+(x-u)*(y-v)+(y-v)^2=r^2) :
      ‖pt x y - pt u v‖=2*r := by
    have h := metric x y u v
    rw [dist_eq_norm,he] at h
    nlinarith [norm_nonneg (pt x y-pt u v)]
  simp only [perimeter,start,rest,steps,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [length _ _ _ _ (√3) (by positivity) (by rw [rt3_sq];ring),
      length _ _ _ _ 8 (by norm_num) (by ring),length _ _ _ _ 3 (by norm_num) (by ring),
      length _ _ _ _ 8 (by norm_num) (by ring),length _ _ _ _ 5 (by norm_num) (by ring),
      length _ _ _ _ 7 (by norm_num) (by ring),length _ _ _ _ 3 (by norm_num) (by ring)]
  ring

def cost (z : ℂ) (zs : List ℂ) (ρ : ℝ) :=
  shoelace z zs/2 + ρ*perimeter (steps z zs) + π*ρ^2

theorem gap (ρ : ℝ) :
    cost start rest ρ - cost firstFrame.start firstFrame.rest ρ =
      (ρ-critical)*(2*√3-6) := by
  unfold cost critical
  rw [area,boundary,firstFrame.area_formula,firstFrame.perimeter_formula,first_count.2]
  norm_num [firstFrame]
  linarith [rt3_sq]

/-- Explicit competitors at 121. The seven-edge hull ties precisely at
the critical value and wins against the indicated frame thereafter. -/
theorem transition :
    points.card=121 ∧ separated points ∧ convexHull ℝ (↑points : Set ℂ)=region ∧
    convexHull ℝ corners=region ∧ firstFrame.realizes 121 37 ∧
    (∀ ρ, cost start rest ρ = cost firstFrame.start firstFrame.rest ρ ↔ ρ=critical) ∧
    ∀ ρ, cost start rest ρ < cost firstFrame.start firstFrame.rest ρ ↔ critical < ρ := by
  have h : 2*√3-6 < 0 := by linarith [rt3_bounds.2]
  refine ⟨size,spacing,hull.1,hull.2,first_realized,fun ρ => ?_,fun ρ => ?_⟩
  · rw [← sub_eq_zero,gap,mul_eq_zero]
    simp [h.ne,sub_eq_zero]
  rw [← sub_neg,gap,mul_neg_iff]
  simp [h,not_lt_of_ge h.le,sub_pos]

end GroemerDisks.Plane.Corner
end

-- GroemerDisks.Small
noncomputable section
namespace GroemerDisks.Plane.Small
open Real
set_option maxHeartbeats 3500000

/-- First and second lattice perimeters in steps, for 3 through 13 sites.
A square can give an earlier second area than the second lattice perimeter. -/
def first (n : ℕ) := [0,0,0,3,4,5,6,6,7,8,8,9,9,10][n]?.getD 0
def nextFrame (n : ℕ) := [0,0,0,4,6,8,10,7,8,9,9,11,10,13][n]?.getD 0
def units (n : ℕ) := [0,0,0,1,2,2,2,1,1,1,1,2,1,3][n]?.getD 0

private def count (p q l h : ℕ) :=
   (2*(p+1)*(q+1) - (l*(l+1)+h*(h+1)))/2

private theorem counted (f : Frame) : count f.p f.q f.l f.h=f.centers.card := by
  rw [f.centers_card]
  unfold count
  have := f.count
  omega

private def test (p q l h : ℕ) : Bool :=
  let n := count p q l h
  let b := 2*(p+q)-(l+h)
  decide (n < 3 ∨ 13 < n ∨ b=first n ∨ nextFrame n ≤ b)

private theorem table :
    (List.range 7).all (fun p => (List.range 7).all (fun q =>
      (List.range (min p q + 1)).all (fun l =>
        (List.range (min p q + 1)).all (fun h => test p q l h)))) = true := by
  decide +kernel

theorem unit_table {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 13) :
    first n < nextFrame n ∧ nextFrame n ≤ 13 ∧
      first n+units n = (if 4 ≤ n ∧ n ≤ 6 then n+2 else nextFrame n) := by
  have h : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- A finite test with an a priori bound. A perimeter smaller than the
second entry is at most 12, so neither rectangle side can exceed six. -/
theorem classify (f : Frame) {n : ℕ} (hc : f.centers.card=n)
    (hn : 3 ≤ n) (hm : n ≤ 13) :
    f.stepsCount=first n ∨ nextFrame n ≤ f.stepsCount := by
  rcases le_or_gt (nextFrame n) f.stepsCount with h|h
  · exact Or.inr h
  have hs := h.trans_le (unit_table hn hm).2.1
  unfold Frame.stepsCount at hs
  have hl := f.lp
  have hr := f.lq
  have ht := f.hp
  have hv := f.hq
  have hp : f.p ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hq : f.q ∈ List.range 7 := List.mem_range.mpr (by omega)
  have h1 : f.l ∈ List.range (min f.p f.q+1) := List.mem_range.mpr (by omega)
  have h2 : f.h ∈ List.range (min f.p f.q+1) := List.mem_range.mpr (by omega)
  have hx := table
  simp only [List.all_eq_true] at hx
  have hx' := hx f.p hp f.q hq f.l h1 f.h h2
  simp only [test, counted, hc, decide_eq_true_eq] at hx'
  exact hx'.resolve_left hn.not_gt |>.resolve_left hm.not_gt

private theorem produce (p q l h n b : ℕ) (hp : l ≤ p) (hq : l ≤ q)
    (hr : h ≤ p) (hs : h ≤ q) (hn : count p q l h = n)
    (hb : 2*(p+q)-(l+h)=b) : ∃ f : Frame, f.realizes n b := by
  let f : Frame := ⟨p,q,l,h,hp,hq,hr,hs⟩
  have hc : f.centers.card=n := (counted f).symm.trans hn
  have hb' : f.stepsCount=b := hb
  exact ⟨f,by have hv := f.realizes_own; rwa [hc,hb'] at hv⟩

/-- Each listed value is realized with actual separated coordinates,
convex-hull identities and the shoelace and perimeter formulas. -/
theorem realize {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 13) :
    (∃ f : Frame, f.realizes n (first n)) ∧ ∃ f : Frame, f.realizes n (nextFrame n) := by
  have h : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · constructor
    · apply produce 1 1 1 0 <;> decide
    apply produce 2 2 2 2 <;> decide
  · constructor
    · apply produce 1 2 1 1 <;> decide
    apply produce 3 3 3 3 <;> decide
  · constructor
    · apply produce 2 2 2 1 <;> decide
    apply produce 4 4 4 4 <;> decide
  · constructor
    · apply produce 2 2 2 0 <;> decide
    apply produce 5 5 5 5 <;> decide
  · constructor
    · apply produce 2 2 1 1 <;> decide
    apply produce 3 3 3 2 <;> decide
  · constructor
    · apply produce 2 3 2 1 <;> decide
    apply produce 3 4 3 3 <;> decide
  · constructor
    · apply produce 3 3 3 1 <;> decide
    apply produce 4 4 4 3 <;> decide
  · constructor
    · apply produce 3 3 2 2 <;> decide
    apply produce 3 3 3 0 <;> decide
  · constructor
    · apply produce 3 4 3 2 <;> decide
    apply produce 5 5 5 4 <;> decide
  · constructor
    · apply produce 3 3 2 1 <;> decide
    apply produce 4 4 4 2 <;> decide
  · constructor
    · apply produce 3 4 3 1 <;> decide
    apply produce 6 6 6 5 <;> decide

theorem best_eq {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 13) : bestSteps n = first n := by
  have hl : (first n+2)^2+3 < 12*n ∧ 12*n ≤ cap (first n) := by
    have h : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hg := threshold_bounds (show 2 ≤ n by omega)
  have ht : threshold n = first n := le_antisymm (floor_bound hg.1 hl.2) (floor_bound hl.1 hg.2)
  obtain ⟨f,hf⟩ := (realize hn hm).1
  have hc := hf.1
  have hb := hf.2.2.2.2.1
  rw [f.perimeter_formula] at hb
  have hs : f.stepsCount=first n := by
    exact_mod_cast (show (f.stepsCount:ℝ)=first n by linarith)
  have hx : ¬Exceptional n (threshold n) := by
    rintro ⟨j,m,he⟩
    have he' : ((threshold n:ℤ)+3)^2+3=12*(n:ℤ)+9^(j+1)*(3*(m:ℤ)+2) := by exact_mod_cast he
    have hd := f.discriminant
    rw [hc,hs,← ht] at hd
    apply no_form ((f.p+f.q:ℤ)-2*(f.l+f.h)) ((f.p:ℤ)-f.q) ((f.l:ℤ)-f.h) m (j+1)
    unfold form
    linarith
  rwa [bestSteps,ite_eq_right hx]

/-- The budget at 13 sites. The input on S is the strict short-edge
price estimate, unless every retained length is exactly two. -/
theorem spread_limit {S U : ℝ} (hu : U ≤ 3*alpha) (hs : S=0 ∨ 2*β*S < U) :
    S < π/4 := by
  rcases hs with h|h
  · rw [h]; linarith [pi_pos]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ β by linarith [beta_bounds.1])
  unfold alpha at hu
  linarith [beta_pi]

/-- A long pair leaves too little for either type of internal vertex.
The two comparison triangles cost at least 0.64 F above the square.
z measures the maximum compensation available from outside. -/
theorem no_long_pair {F z : ℝ} (hf : 0 ≤ F) (hz : 0 ≤ z)
    (hu : 2*alpha+0.64*F+2*β*z ≤ 3*alpha)
    (hv : π/12 < z ∨ π/6 ≤ F/2+z) : False := by
  have hp := mul_nonneg (sub_nonneg.mpr beta_bounds.1.le) hz
  have hb : 2*β*(π/12)=alpha := by unfold alpha; linarith [beta_pi]
  have ha : alpha < 0.268 := by unfold alpha; linarith [rt3_bounds.1]
  rcases hv with h|h
  · linarith [mul_lt_mul_of_pos_left h (show 0 < β by linarith [beta_bounds.1])]
  linarith [pi_gt_d2]

section Edges
variable {ι : Type*} [DecidableEq ι] {edges A B : Finset ι} {price : ι → ℝ}

theorem separate (ha : A ⊆ edges) (hb : B ⊆ edges)
    (hp : ∀ e ∈ edges, 0 ≤ price e) (hs : ∑ e ∈ edges, price e < π/4)
    (h1 : π/6 ≤ ∑ e ∈ A, price e) (h2 : π/12 ≤ ∑ e ∈ B, price e)
    (hd : Disjoint A B) : False := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset ha hb)
    (fun e he _ => hp e he)
  rw [Finset.sum_union hd] at h
  linarith

/-- A and B are the two sets of spokes. Each edge can pay at most twice
toward the rest of the boundary. A shared spoke reduces the multiplicity
to one throughout their union by the one-chord geometry. -/
theorem shared (ha : A ⊆ edges) (hb : B ⊆ edges) (hp : ∀ e ∈ edges, 0 ≤ price e)
    (hs : ∑ e ∈ edges, price e < π/4)
    (h1 : π/6 ≤ ∑ e ∈ A, price e) (h2 : π/6 ≤ ∑ e ∈ B, price e)
    (gain : ι → ℝ) (ht : π/3 ≤ ∑ e ∈ edges, gain e)
    (hg : ∀ e ∈ edges, gain e ≤ 2*price e)
    (hc : ∀ c ∈ A, c ∈ B → ∀ e ∈ A ∪ B, gain e ≤ price e) : False := by
  have hh : ¬Disjoint A B :=
    separate ha hb hp hs h1 (by linarith [pi_pos])
  obtain ⟨c,hca,hcb⟩ := Finset.not_disjoint_iff.mp hh
  have hd := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun e => 2*price e-gain e)
    ha (fun e he _ => sub_nonneg.mpr (hg e he))
  have hl : ∑ e ∈ A, price e ≤ ∑ e ∈ A, (2*price e-gain e) := by
    apply Finset.sum_le_sum
    intro e he
    linarith [hc c hca hcb e (Finset.mem_union_left B he)]
  have hm := hl.trans hd
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hm
  linarith

end Edges
end GroemerDisks.Plane.Small
end

-- GroemerDisks
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 1000000

/-- Saving one step when two child estimates are joined. -/
theorem join_saving (x y : ℕ) : cap x + cap y ≤ cap (x+y+2) := by
  unfold cap
  nlinarith [Nat.zero_le (x*y), Nat.zero_le x, Nat.zero_le y]

/-- No step can be saved in a tight first peel with positive remaining curvature. -/
theorem tight_peel {m n b r x : ℕ} (hr : 1 ≤ r) (hn : n ≤ b+m)
    (hc : 12*m ≤ cap x) (hs : x+6 ≤ b+r) (ht : cap (b+r-1) < 12*n) :
    x+6=b+r ∧ (1 ≤ x → cap (x-1) < 12*m) := by
  have ha : x+6=b+r := by
    by_contra h
    let y := b+r-7
    have hy : x ≤ y := by unfold y; omega
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hy 3) 2
    have h2 : b+r-1+3=y+3+6 := by unfold y; omega
    have h3 : b ≤ y+6 := by unfold y; omega
    unfold cap at *
    rw [h2] at ht
    nlinarith
  refine ⟨ha, ?_⟩
  intro hx
  rw [← ha] at ht
  unfold cap at *
  have h5 : x+6-1+3=x-1+3+6 := by omega
  rw [h5] at ht
  have h6 : b ≤ x-1+6 := by omega
  nlinarith

/-- Short-angle comparison after the cotangent imbalance estimate. -/
theorem short_angle {u v D : ℝ}
    (hs : v < 0.2 → 0.19+0.25*(2*u-v)^2 ≤ D)
    (hl : 0.2 ≤ v → max 0.19 (0.51*v)+0.40*(2*u-v)^2 ≤ D) :
    0.65*u < D := by
  rcases lt_or_ge v 0.2 with h|h
  · linarith [hs h,sq_nonneg (2*u-v-0.65)]
  have hx := hl h
  have h1 := le_max_left (0.19:ℝ) (0.51*v)
  have h2 := le_max_right (0.19:ℝ) (0.51*v)
  linarith [sq_nonneg (2*u-v-0.40625)]

/-- Combining the positive angle excess with the across-edge contribution. -/
theorem opposite_edge {w D N : ℝ} (hw : 0 ≤ w) (hd : 0.51*w ≤ D)
    (he : π/6 ≤ w → 0.51*w+(w-π/6)^2 ≤ D)
    (hn : min 0.19 (0.65*w) ≤ N) : 0.77*w ≤ D+N := by
  rcases min_choice (0.19:ℝ) (0.65*w) with h|h <;> rw [h] at hn
  · rcases le_total (π/6) w with ht|ht
    · linarith [he ht,pi_lt_d2,sq_nonneg (w-π/6-0.13)]
    linarith [pi_lt_d2]
  linarith

/-- At the inclusive upper endpoint of the parametric density interval. -/
theorem parameter_budget {r a U : ℝ} (hr : 1 ≤ r) (hi : r=1 ∨ 2 ≤ r)
    (ha : a ≤ 3*(2-√3)/2)
    (hs : r=1 → 0.77*π/3 ≤ U)
    (hl : 2 ≤ r → 0.65*π/3+2*(2-√3)*(r-1) ≤ U) :
    a*(r+1) < U := by
  have h3 : 1.732 < √3 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  rcases hi with h|h
  · subst r
    linarith [hs rfl, pi_gt_d2]
  have hu : 0 < 2-√3 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith [hl h,pi_gt_d2,mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ r+1),
    mul_nonneg hu.le (sub_nonneg.mpr h)]

end GroemerDisks
end

#print axioms GroemerDisks.Face.triangle_lemma
#print axioms GroemerDisks.mesh_bound
#print axioms GroemerDisks.last_step
#print axioms GroemerDisks.certificate_theorem
#print axioms GroemerDisks.exceptional_121
#print axioms GroemerDisks.Mesh.distance_stability
#print axioms GroemerDisks.Mesh.closed_alternatives
#print axioms GroemerDisks.Plane.coordinates
#print axioms GroemerDisks.Plane.first_optimum
#print axioms GroemerDisks.Plane.of_rep
#print axioms GroemerDisks.Mesh.second_window
#print axioms GroemerDisks.Face.twice_price
#print axioms GroemerDisks.Mesh.weighted
#print axioms GroemerDisks.Notch.unit_budget
#print axioms GroemerDisks.Notch.Fan.rigid
#print axioms GroemerDisks.Mesh.missing_step
#print axioms GroemerDisks.Mesh.interval
#print axioms GroemerDisks.Plane.Corner.transition
#print axioms GroemerDisks.Plane.Small.classify
#print axioms GroemerDisks.Plane.Small.realize
#print axioms GroemerDisks.Plane.Small.shared
#print axioms GroemerDisks.Plane.Net.boundary_bound
#print axioms GroemerDisks.Plane.Net.through_ten
#print axioms GroemerDisks.Plane.Net.reduce_all
#print axioms GroemerDisks.Plane.Net.first_short
#print axioms GroemerDisks.Plane.Net.all_sites
#print axioms GroemerDisks.Plane.Net.disk_inequality
#print axioms GroemerDisks.Plane.Net.all_121
#print axioms GroemerDisks.Plane.Net.minimum_121
#print axioms GroemerDisks.Plane.Net.Cell.intersection
#print axioms GroemerDisks.Plane.Net.cell_cover
#print axioms GroemerDisks.Plane.Net.UnitMesh.tiles
#print axioms GroemerDisks.Plane.Net.geometric_rigidity
#print axioms GroemerDisks.Plane.Net.Arithmetic.million_frames
#print axioms GroemerDisks.Plane.Net.sharp_of_upper
#print axioms GroemerDisks.Plane.Net.sharp_of_dickson
#print axioms GroemerDisks.Plane.Net.through_million
#print axioms GroemerDisks.Plane.Net.tiled_121
