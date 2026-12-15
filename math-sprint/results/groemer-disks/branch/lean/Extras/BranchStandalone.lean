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

-- lean/Extras/Radial.lean
open Real
noncomputable section
namespace GroemerDisks.Radial
set_option maxHeartbeats 3000000

def shift (x : ℝ) := min (x-2) 0.63
def credit (x : ℝ) := 0.57 * shift x

theorem bounds {x : ℝ} (hx : 2 ≤ x) : 0 ≤ shift x ∧ shift x ≤ 0.63 :=
  ⟨le_min (by linarith) (by norm_num),min_le_right _ _⟩

private theorem root {x : ℝ} (h : 2 ≤ x) : 1+0.23*shift x ≤ √(x/2) := by
  obtain ⟨hl,hu⟩ := bounds h
  have hh : shift x ≤ x-2 := min_le_left _ _
  have ht : (1+0.23*shift x)^2 ≤ x/2 := by
    linarith [mul_le_mul_of_nonneg_left hu hl]
  nlinarith [sq_sqrt (show 0 ≤ x/2 by linarith),sqrt_nonneg (x/2)]

theorem projected {x y l J : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hl : 2 ≤ l)
    (hj : 0 < J) (ha : J < π/2) (he : l^2=x^2+y^2-2*x*y*cos J) :
    (2+0.46*(shift x+shift y))*(2*sin (J/2)) ≤ l := by
  have hp := pi_pos
  have hu := (bounds hx).1
  have hv := (bounds hy).1
  have hb := mul_le_mul (root hx) (root hy) (by linarith) (sqrt_nonneg _)
  have hh : 2+0.46*(shift x+shift y) ≤ 2*√(x/2)*√(y/2) := by
    linarith [mul_nonneg hu hv]
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < J/2 by linarith) (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*sin (J/2) by linarith))
  have hm : (2*√(x/2)*√(y/2)*(2*sin (J/2)))^2 ≤ l^2 := by
    simp only [mul_pow,sq_sqrt (show 0 ≤ x/2 by linarith),sq_sqrt (show 0 ≤ y/2 by linarith),
      sin_sq_eq_half_sub,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    nlinarith [sq_nonneg (x-y)]
  by_contra! hn
  nlinarith

theorem rising {J : ℝ} (hj : π/3 ≤ J) (ha : J < π/2) :
    1.58*(J-π/3) ≤ 4*sin (J/2)-2 := by
  have hp := pi_pos
  rcases hj.eq_or_lt with h|h
  · rw [← h,show π/3/2=π/6 by ring,sin_pi_div_six]
    linarith
  have ht := strictConcaveOn_sin_Icc.secant_strict_mono (a:=π/6) (x:=J/2) (y:=π/4)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    (by linarith) (by linarith) (by linarith)
  rw [sin_pi_div_four,sin_pi_div_six] at ht
  have hr : (0.79:ℝ) < (√2/2-1/2)/(π/4-π/6) :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith [rt2_bounds.1,pi_lt_d4])
  linarith [(lt_div_iff₀ (by linarith : 0 < J/2-π/6)).mp (hr.trans ht)]

theorem falling {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.25) :
    1-0.90*d ≤ 2*sin ((π/3-d)/2) := by
  rw [show (π/3-d)/2=π/6-d/2 by ring,sin_sub,sin_pi_div_six,cos_pi_div_six]
  have hs := sin_le (show 0 ≤ d/2 by linarith)
  linarith [one_sub_sq_div_two_le_cos (x:=d/2),
    mul_le_mul_of_nonneg_left hs (sqrt_nonneg 3),
    mul_le_mul_of_nonneg_right rt3_bounds.2.le hd,
    mul_le_mul_of_nonneg_right hu hd]

/-- Actual cap-q cost and the exposed edge. J need not be largest.
The sides x,y,l of the given triangle are supplied in the chosen order
via their separation, cosine law and the minimum-angle comparison. -/
theorem exposed (f : Face) {x y l J : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hl : 2 ≤ l)
    (hj : f.z ≤ J) (ha : J < π/2) (he : l^2=x^2+y^2-2*x*y*cos J) :
    f.Q-√3+critical*(l-2) ≥ 1.95*(J-π/3)+credit x+credit y := by
  obtain ⟨h1,h2⟩ := bounds hx
  obtain ⟨h3,h4⟩ := bounds hy
  have hs := projected hx hy hl (f.hz.trans_le hj) ha he
  have hr : 1.25 ≤ critical := by unfold critical;linarith [rt3_bounds.1]
  have hp := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hl)
  have hq := f.twice_price.1
  have hb : 0.51 < β := by
    have hu : (√3 : ℝ) < 1.7321 := by nlinarith [rt3_sq,rt3_bounds.1]
    unfold β;rw [lt_div_iff₀ pi_pos];linarith [hu,pi_lt_d4]
  have hn := mul_nonneg (show 0 ≤ β by linarith) (sub_nonneg.mpr f.zsmall)
  unfold credit
  rcases le_total (π/3) J with hv|hv
  · have hu := rising hv ha
    have hd : 0 ≤ 2*sin (J/2)-1 := by linarith
    linarith [mul_nonneg (add_nonneg h1 h3) hd]
  have hz := mul_le_mul_of_nonneg_left (show π/3-J ≤ π/3-f.z by linarith)
    (show 0 ≤ β by linarith)
  have hv' := mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr hv)
  rcases le_total 0.25 (π/3-J) with ht|ht
  · linarith
  have hh := falling (sub_nonneg.mpr hv) ht
  rw [sub_sub_cancel] at hh
  have ht' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2+0.46*(shift x+shift y) by linarith)
  have hu := mul_le_mul_of_nonneg_right
    (show 2+0.46*(shift x+shift y) ≤ 2.63 by linarith) (sub_nonneg.mpr hv)
  linarith

theorem chord_balance {J excess H : ℝ} (hh : H ≤ 0.7182) (hn : 0 ≤ excess)
    (ht : π/2 ≤ J → alpha+(J-π/2)^2+0.51*(J-π/2) ≤ excess) :
    1.95*(J-π/3)+H ≤ excess+2 := by
  rcases le_total J (π/2) with h|h
  · linarith [pi_lt_d2]
  have he := ht h
  unfold alpha at he
  linarith [sq_nonneg (J-π/2-0.72),rt3_bounds.2,pi_lt_d2]

theorem obstruction {U b L k r : ℝ} (hk : 1 ≤ k) (hr : k ≤ r)
    (hb : L ≤ b+r) (hu : 1.95*(π/3)*k + 4*alpha*(r-k) ≤ U) :
    L+1 < b+U := by
  have ha : 1 < 4*alpha := by unfold alpha;linarith [rt3_bounds.2]
  linarith [mul_le_mul_of_nonneg_right ha.le (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_right pi_gt_d2.le (show 0 ≤ k by linarith)]

end GroemerDisks.Radial
end
#print axioms GroemerDisks.Radial.bounds
#print axioms GroemerDisks.Radial.projected
#print axioms GroemerDisks.Radial.rising
#print axioms GroemerDisks.Radial.falling
#print axioms GroemerDisks.Radial.exposed
#print axioms GroemerDisks.Radial.chord_balance
#print axioms GroemerDisks.Radial.obstruction

-- outer/lean/Outer.lean
noncomputable section
namespace GroemerDisks.Outer
open Real Notch
set_option maxHeartbeats 2500000

def tau : ℝ := π/3
def gamma : ℝ := 2*β
def credit (x : ℝ) := 0.57*min (x-2) 0.63
def transfer (a : ℝ) := min (1.04*(a-2)) 1.49
def capacity (x : ℝ) := ((x+3)^2+3)/12

theorem narrow : 1.0716 < 4*alpha ∧ 4*alpha < 1.072 ∧
    1.02 < gamma ∧ gamma < 1.024 ∧ 2 < 1.91*tau := by
  have hr : √3 < (1.7321 : ℝ) := by nlinarith [rt3_sq,rt3_bounds.1]
  have hg : gamma*π = 12*(2-√3) := by unfold gamma; linarith [beta_pi]
  unfold alpha tau
  refine ⟨by linarith,by linarith [rt3_bounds.1],?_,?_,by linarith [pi_gt_d4]⟩
  · apply lt_of_mul_lt_mul_right _ pi_pos.le
    linarith [pi_lt_d4]
  · apply lt_of_mul_lt_mul_right _ pi_pos.le
    linarith [pi_gt_d4,rt3_bounds.1]

theorem merge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    capacity x + capacity y ≤ capacity (x+y+2) := by
  unfold capacity
  nlinarith [mul_nonneg hx hy]

theorem no_spare {b L n : ℝ} (hb : b ≤ L-1) (hn : capacity (L-1) < n) :
    b + capacity (L-7) < n := by
  unfold capacity at *
  linarith

theorem budget {j r U T : ℝ} (hj : 1 ≤ j) (hr : j ≤ r)
    (hc : r = j ∨ j+1 ≤ r) (hu : 4*alpha*r ≤ U)
    (ht : 0 ≤ T) (hb : U+T ≤ j+1) :
    r=j ∧ T < 0.929 ∧ j < 14 := by
  have e := mul_lt_mul_of_pos_right narrow.1 (show 0 < r by linarith)
  rcases hc with h|h
  · exact ⟨h,by linarith,by linarith⟩
  · linarith

theorem forbidden_bonus {j U T : ℝ} (hj : 1 ≤ j)
    (h : 4*alpha*j+0.929 ≤ U+T) : j+1 < U+T := by
  linarith [mul_lt_mul_of_pos_right narrow.1 (show 0 < j by linarith)]

theorem paired {a x y z t d w I J : ℝ}
    (hi : transfer a+1.91*d-credit x-credit y ≤ I)
    (hj : 1.91*w+credit z+credit t-transfer a ≤ J) :
    1.91*(w+d)+credit z+credit t-credit x-credit y ≤ I+J := by
  linarith

theorem double_fan {m D t : ℝ} (hm : 4 ≤ m) (hd : (m-3)*tau ≤ D+t) :
    0.478 < 1.4*(D+t)-0.494*(m-2) := by
  unfold tau at *
  linarith [mul_le_mul_of_nonneg_right pi_gt_d4.le (show 0 ≤ m-3 by linarith)]

theorem single_fan {m D t : ℝ} (hd : (m-3)*tau ≤ D+t) :
    2*(0.70*tau)+(m-4)*(1.4*tau) ≤ 1.4*(D+t) := by
  linarith

theorem restored_tip {m D t V v b : ℝ} (hm : 4 ≤ m)
    (hd : (m-3)*tau ≤ D+t) (hv : v/2-b/4 ≤ V) :
    v/4-0.312 ≤ 0.5*(D+t-(tau-V)) - 0.156*(m-2)+0.125*b := by
  unfold tau at *
  linarith [mul_le_mul_of_nonneg_right pi_gt_d4.le (show 0 ≤ m-4 by linarith)]

private theorem trig_lower {x a b : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) (hb : x ≤ b) :
    1-b^2/2 ≤ cos x ∧ a-b^3/6 ≤ sin x := by
  have ht : 0 ≤ x := by linarith
  have h₂ := pow_le_pow_left₀ ht hb 2
  have h₃ := pow_le_pow_left₀ ht hb 3
  exact ⟨by linarith [one_sub_sq_div_two_le_cos (x:=x)],by linarith [sin_ge_sub_cube ht]⟩

private theorem profile_lower {v r s : ℝ} (hs : s ≤ sin v) (hc : r ≤ cos (v/2)) :
    2*s-4*1.36605*(1-r) ≤ profile v := by
  have hr : critical ≤ 1.36605 := by unfold critical; nlinarith [rt3_sq,rt3_bounds.1]
  unfold profile
  linarith [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (cos_le_one (v/2)))]

theorem low_endpoint : 0.933 < profile (19*π/90) := by
  obtain ⟨ca,sa⟩ := trig_lower (x:=2*π/45) (a:=0.13962) (b:=0.13963)
    (by norm_num) (by linarith [pi_gt_d4]) (by linarith [pi_lt_d4])
  obtain ⟨cb,sb⟩ := trig_lower (x:=11*π/180) (a:=0.19198) (b:=0.19199)
    (by norm_num) (by linarith [pi_gt_d4]) (by linarith [pi_lt_d4])
  have hs : 0.61562 ≤ sin (19*π/90) := by
    rw [show 19*π/90=π/6+2*π/45 by ring,sin_add,sin_pi_div_six,cos_pi_div_six]
    linarith [mul_le_mul_of_nonneg_right rt3_bounds.1.le
      (show 0 ≤ sin (2*π/45) by linarith)]
  have hc : 0.94543 ≤ cos (19*π/90/2) := by
    rw [show 19*π/90/2=π/6-11*π/180 by ring,cos_sub,sin_pi_div_six,cos_pi_div_six]
    linarith [mul_le_mul_of_nonneg_right rt3_bounds.1.le
      (show 0 ≤ cos (11*π/180) by linarith)]
  linarith [profile_lower hs hc]

theorem high_endpoint : 0.94 < profile (11*π/30) := by
  obtain ⟨ca,sa⟩ := trig_lower (x:=π/30) (a:=0.10471) (b:=0.10473)
    (by norm_num) (by linarith [pi_gt_d4]) (by linarith [pi_lt_d4])
  obtain ⟨cb,_⟩ := trig_lower (x:=π/60) (a:=0) (b:=0.05237)
    (by norm_num) (by linarith [pi_gt_d4]) (by linarith [pi_lt_d4])
  have hs : 0.9134 ≤ sin (11*π/30) := by
    rw [show 11*π/30=π/3+π/30 by ring,sin_add,sin_pi_div_three,cos_pi_div_three]
    linarith [mul_le_mul_of_nonneg_right rt3_bounds.1.le
      (show 0 ≤ cos (π/30) by linarith)]
  have hc : 0.8386 ≤ cos (11*π/30/2) := by
    rw [show 11*π/30/2=π/6+π/60 by ring,cos_add,sin_pi_div_six,cos_pi_div_six]
    linarith [mul_le_mul_of_nonneg_right rt3_bounds.1.le
      (show 0 ≤ cos (π/60) by linarith),sin_le (show 0 ≤ π/60 by linarith [pi_pos]),pi_lt_d4]
  linarith [profile_lower hs hc]

theorem short_price {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 19*π/90) :
    1.4*v ≤ profile v := by
  let t := v/(19*π/90)
  have hp := pi_pos
  have ht : 0 ≤ t := div_nonneg hv (by linarith)
  have hu' : t ≤ 1 := (div_le_one (by linarith : 0 < 19*π/90)).mpr hu
  have h := Notch.chord (x:=0) (y:=19*π/90) le_rfl (by linarith)
    (by linarith) (by linarith) (sub_nonneg.mpr hu') ht (by ring)
  have et : t*(19*π/90)=v := div_mul_cancel₀ _ (by linarith : 19*π/90 ≠ 0)
  rw [mul_zero,zero_add,et,show profile 0 = 0 by simp [profile]] at h
  linarith [mul_le_mul_of_nonneg_left low_endpoint.le ht,
    mul_le_mul_of_nonneg_left pi_lt_d4.le ht]

theorem middle_price {v : ℝ} (hl : 19*π/90 ≤ v) (hu : v ≤ 11*π/30) :
    0.929 < profile v := by
  let t := (v-19*π/90)/(11*π/30-19*π/90)
  have hp := pi_pos
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have hu' : t ≤ 1 := (div_le_one (by linarith : 0 < 11*π/30-19*π/90)).mpr (by linarith)
  have h := Notch.chord (x:=19*π/90) (y:=11*π/30) (by linarith) (by linarith)
    (by linarith) (by linarith) (sub_nonneg.mpr hu') ht (by ring)
  have et : t*(11*π/30-19*π/90)=v-19*π/90 :=
    div_mul_cancel₀ _ (by linarith : 11*π/30-19*π/90 ≠ 0)
  rw [show (1-t)*(19*π/90)+t*(11*π/30)=v by linarith] at h
  linarith [mul_le_mul_of_nonneg_left high_endpoint.le ht,
    mul_le_mul_of_nonneg_left low_endpoint.le (sub_nonneg.mpr hu')]

theorem restored_surplus {v : ℝ} (hl : 11*π/30 ≤ v) (hu : v ≤ π/2) :
    0.929 < 1+profile v-gamma*(2*tau-v)+v/4-0.312 ∧
    1.91*(2*tau-v) < 1+profile v := by
  let t := (v-11*π/30)/(π/2-11*π/30)
  have hp := pi_pos
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have hu' : t ≤ 1 := (div_le_one (by linarith : 0 < π/2-11*π/30)).mpr (by linarith)
  have h := Notch.chord (x:=11*π/30) (y:=π/2) (by linarith) (by linarith)
    (by linarith) le_rfl (sub_nonneg.mpr hu') ht (by ring)
  have idt : t*(π/2-11*π/30)=v-11*π/30 :=
    div_mul_cancel₀ _ (by linarith : π/2-11*π/30 ≠ 0)
  rw [show (1-t)*(11*π/30)+t*(π/2)=v by linarith] at h
  have ee := mul_le_mul_of_nonneg_left high_endpoint.le (sub_nonneg.mpr hu')
  have ff := mul_le_mul_of_nonneg_left at_half.le ht
  have gg := mul_le_mul_of_nonneg_right pi_gt_d4.le ht
  have hh := mul_le_mul_of_nonneg_right narrow.2.2.2.1.le
    (show 0 ≤ 2*tau-v by unfold tau; linarith)
  unfold tau at *
  constructor <;> linarith [pi_lt_d4]

theorem step {K h U creditIn creditOut : ℝ} (hh : 0 ≤ h)
    (hc : 1.91*tau*K-2*h+creditOut-creditIn ≤ U) :
    1.91*tau*(K-h)+creditOut-creditIn ≤ U := by
  linarith [mul_le_mul_of_nonneg_right narrow.2.2.2.2.le hh]

/-- One entry records the gain K-h, the price received from its parent,
the price passed to its child and the net surplus of this layer. -/
structure Entry where
  gain : ℝ
  incoming : ℝ
  outgoing : ℝ
  net : ℝ
  paid : 1.91*tau*gain + outgoing-incoming ≤ net

def links : List Entry → ℝ → ℝ → Prop
  | [], x, y => x=y
  | e::es, x, y => e.incoming=x ∧ links es e.outgoing y

theorem telescope (es : List Entry) {x y : ℝ} (h : links es x y) :
    1.91*tau*(es.map Entry.gain).sum + y-x ≤ (es.map Entry.net).sum := by
  induction es generalizing x with
  | nil => simp only [links] at h; simp [h]
  | cons e es ih =>
    obtain ⟨hx,hs⟩ := h
    simp only [List.map_cons,List.sum_cons]
    linarith [e.paid,ih hs]

theorem obstruction {j k U : ℝ} (hk : 1 ≤ k) (hj : k ≤ j)
    (hu : 1.91*tau*k+4*alpha*(j-k) ≤ U) : j+1 < U := by
  linarith [mul_lt_mul_of_pos_right narrow.2.2.2.2 (show 0 < k by linarith),
    mul_le_mul_of_nonneg_right narrow.1.le (sub_nonneg.mpr hj)]

def strong : ℝ := 1.96*tau

theorem double_chord {u v w t x y : ℝ} (hw : w+t ≤ tau)
    (hu : x+0.20 ≤ u+0.70*(tau/2-w))
    (hv : y+0.20 ≤ v+0.70*(tau/2-t)) :
    1.96*(w+t)-strong + x+y+0.40 ≤ u+v := by
  unfold strong
  linarith

theorem prefix_cost {j k loss U ii jj bonus : ℝ}
    (hj : 1 ≤ j) (hk : 1 ≤ k)
    (budget' : U ≤ j+1)
    (balance : strong*(k-loss)+4*alpha*(j-k)+bonus+2*(jj-ii) ≤ U) :
    (strong-4*alpha)*k+(4*alpha-1)*j-1+bonus+2*jj ≤ 2*ii+strong*loss ∧
    0.0525+bonus+2*jj < 2*ii+strong*loss := by
  have hc : 2.0525 < strong := by unfold strong tau; linarith [pi_gt_d6]
  have hk' := mul_le_mul_of_nonneg_left hk (show 0 ≤ strong-4*alpha by
    linarith [narrow.2.1])
  have hj' := mul_le_mul_of_nonneg_left hj (show 0 ≤ 4*alpha-1 by
    linarith [narrow.1])
  constructor <;> linarith

theorem stretched {x : ℝ} (he : 0.0525 < 2*credit x) :
    2.046 < x := by
  unfold credit at he
  linarith [min_le_left (x-2) (0.63 : ℝ)]

theorem count_edges {j k H U ii : ℝ}
    (hj : 1 ≤ j) (hk : 1 ≤ k)
    (budget' : U ≤ j+1) (cost : ii ≤ 0.3591*H)
    (balance : strong*k+4*alpha*(j-k)-2*ii ≤ U) :
    0.9805*k+0.0716*j-1 < 0.7182*H := by
  have hc : 2.0525 < strong := by unfold strong tau; linarith [pi_gt_d6]
  linarith [mul_lt_mul_of_pos_right (show 0.9805 < strong-4*alpha by
    linarith [narrow.2.1]) (show 0 < k by linarith),
    mul_lt_mul_of_pos_right narrow.1 (show 0 < j by linarith)]

end GroemerDisks.Outer
end
#print axioms GroemerDisks.Outer.narrow
#print axioms GroemerDisks.Outer.merge
#print axioms GroemerDisks.Outer.no_spare
#print axioms GroemerDisks.Outer.budget
#print axioms GroemerDisks.Outer.forbidden_bonus
#print axioms GroemerDisks.Outer.paired
#print axioms GroemerDisks.Outer.double_fan
#print axioms GroemerDisks.Outer.single_fan
#print axioms GroemerDisks.Outer.restored_tip
#print axioms GroemerDisks.Outer.low_endpoint
#print axioms GroemerDisks.Outer.high_endpoint
#print axioms GroemerDisks.Outer.short_price
#print axioms GroemerDisks.Outer.middle_price
#print axioms GroemerDisks.Outer.restored_surplus
#print axioms GroemerDisks.Outer.step
#print axioms GroemerDisks.Outer.telescope
#print axioms GroemerDisks.Outer.obstruction
#print axioms GroemerDisks.Outer.double_chord
#print axioms GroemerDisks.Outer.prefix_cost
#print axioms GroemerDisks.Outer.stretched
#print axioms GroemerDisks.Outer.count_edges

-- defects/lean/Defects.lean
noncomputable section
namespace GroemerDisks.Defects
open Real
set_option maxHeartbeats 3000000

def tau : ℝ := π/3
def unit : ℝ := 0.956*tau
def radius : ℝ := √3/2+0.405

theorem constants : 1.001 < unit ∧ 0.429 < 0.8*tau-0.408 ∧
    improved < radius ∧ radius < critical ∧ 2*radius-√3=0.81 := by
  unfold unit tau improved radius critical
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [pi_gt_d4,rt3_bounds.1,rt3_bounds.2]

/-- One central radial edge occurs for each letter except the two ends of a run. -/
def central (runs : List ℕ) := (runs.map (fun z => z-2)).sum

theorem central_le (runs : List ℕ) : central runs ≤ runs.sum-2 := by
  induction runs with
  | nil => simp [central]
  | cons x l ih =>
    simp only [central,List.map_cons,List.sum_cons] at *
    omega

theorem ring_le {D : ℕ} {runs : List ℕ} (h : runs.sum + 4 ≤ D) :
    central runs ≤ D-6 := by
  have := central_le runs
  omega

/-- After the base prices at the two ends of the shared edge cancel,
only the signed sum of the deviations survives. -/
theorem pairing {x y d w b : ℝ} (hx : 0.956*w-b ≤ x) (hy : 0.8*d+b ≤ y) :
    0.956*w+0.8*d ≤ x+y := by linarith

theorem mixed {x y a b p u i : ℝ}
    (hx : 0.956*a+0.8*b+p-u ≤ x) (hy : 0.8*i+u ≤ y) :
    0.956*a+0.8*(b+i)+p ≤ x+y := by linarith

/-- The abstract triangle ledger keeps both incoming and outgoing prices. -/
structure Row where
  surplus : ℝ
  angleCost : ℝ
  give : ℝ
  take : ℝ
  penalty : ℝ
  paid : angleCost + give - take - penalty ≤ surplus

theorem sum_rows (r : List Row) :
    (r.map Row.angleCost).sum + (r.map Row.give).sum -
    (r.map Row.take).sum - (r.map Row.penalty).sum ≤ (r.map Row.surplus).sum := by
  induction r with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    linarith [x.paid]

structure Ledger (E price loss : ℝ) where
  rows : List Row
  rim : ℝ
  covers : price ≤ (rows.map Row.angleCost).sum
  transfers : (rows.map Row.take).sum ≤ (rows.map Row.give).sum + rim
  losses : (rows.map Row.penalty).sum ≤ loss
  estimate : (rows.map Row.surplus).sum+rim ≤ E

theorem total {E price loss : ℝ} (r : Ledger E price loss) : price-loss ≤ E := by
  linarith [r.covers,r.transfers,r.losses,r.estimate,sum_rows r.rows]

/-- Data supplied by the planar arguments. In the special case j=1
the independent two-unit ledger is required. -/
inductive Estimate (E j : ℝ) : Prop where
  | full (r : Ledger E (unit*(j+1)) 0)
  | chords (hj : 2 ≤ j) (h : ℝ) (hh : 1 ≤ h) (r : Ledger E (unit*(j+h)) (0.563*h))
  | ring (hj : 2 ≤ j) (D : ℕ) (runs : List ℕ) (hd : 7 ≤ D)
      (h : runs.sum+4 ≤ D)
      (r : Ledger E (unit*j + 0.8*tau*((D:ℝ)-6)) (0.408*(central runs:ℝ)))

theorem ring_price {D : ℕ} {runs : List ℕ} (hd : 7 ≤ D) (h : runs.sum+4 ≤ D) :
    0.429 < 0.8*tau*((D:ℝ)-6)-0.408*(central runs:ℝ) := by
  have h1 : (7:ℝ) ≤ D := by exact_mod_cast hd
  have h2 : (central runs:ℝ)+6 ≤ D := by
    exact_mod_cast (show central runs+6 ≤ D by have := ring_le h; omega)
  have hh := mul_lt_mul_of_pos_right constants.2.1 (show 0 < (D:ℝ)-6 by linarith)
  linarith

theorem strict {E j : ℝ} (hj : 1 ≤ j) (price : Estimate E j) :
    0.81*(j+1) < E ∧ (j=1 → 2 < E) := by
  have h0 := mul_lt_mul_of_pos_right constants.1 (show 0 < j by linarith)
  cases price with
  | full r => constructor <;> try intro
              all_goals linarith [constants.1,total r]
  | chords _ h hh r =>
    have ht := mul_lt_mul_of_pos_right constants.1 (show 0 < h by linarith)
    exact ⟨by linarith [total r],by intro;linarith⟩
  | ring _ D runs hd h r =>
    exact ⟨by linarith [total r,ring_price hd h],by intro;linarith⟩

variable {n : ℕ} (m : Mesh n)

def Input := m.b < threshold n → m.A+critical*m.P ≤ target n (bestSteps n) critical →
    Estimate (m.retained 1) ((threshold n:ℝ)-m.b)

theorem one_step (hx : Exceptional n (threshold n)) (hp : Input m)
    (hb : m.b+1=threshold n) :
    target n (bestSteps n) critical < m.A+critical*m.P := by
  by_contra! hh
  have hj : (threshold n:ℝ)-m.b=1 := by
    have h : (m.b:ℝ)+1=threshold n := by exact_mod_cast hb
    linarith
  have hg := (strict (by linarith : (1:ℝ) ≤ (threshold n:ℝ)-m.b)
    (hp (by omega) hh)).2 hj
  have ht := m.cuts.positive crit_range.1.le (show critical ≤ 1.41 by linarith [crit_range.2])
  have hr := (m.retained_nonneg crit_range.1.le).2
  have hs : bestSteps n=m.b+2 := by rw [bestSteps,ite_eq_left hx]; omega
  rw [m.split_cost,hs] at hh
  unfold target at hh
  unfold Mesh.retained at hg hr
  unfold critical at *
  push_cast at hh
  linarith [ht.1]

theorem at_critical (hn : 2 ≤ n) (hb : m.b ≠ bestSteps n)
    {ρ : ℝ} (hl : 1 ≤ ρ) (hu : ρ < critical)
    (h : m.A+ρ*m.P ≤ target n (bestSteps n) ρ) :
    m.A+critical*m.P < target n (bestSteps n) critical := by
  have hi := certificate_theorem hn m
  have hs : candidate n (bestSteps n) < m.A+m.P :=
    lt_of_le_of_ne hi.1 (fun he => hb (hi.2.mp he.symm).1)
  unfold candidate alpha at hs
  unfold target at *
  have hd : m.P < 2*(bestSteps n:ℝ) := by
    by_contra! hg
    linarith [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hl)]
  linarith [mul_lt_mul_of_pos_left hd (sub_pos.mpr hu)]

/-- New parametric comparison, conditional on the supplied geometric ledgers
and the one-cut fan hypothesis from the parent manuscript. -/
theorem interval (hn : 2 ≤ n) (hx : Exceptional n (threshold n))
    (hp : Input m) (hf : m.HasFan)
    {ρ : ℝ} (hl : 1 ≤ ρ) (hu : ρ ≤ radius) :
    target n (bestSteps n) ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=target n (bestSteps n) ρ ↔ m.Sharp (bestSteps n)) := by
  have hback (h : m.Sharp (bestSteps n)) : m.A+ρ*m.P=target n (bestSteps n) ρ := by
    have he := (certificate_theorem hn m).2.mpr h
    unfold candidate alpha at he
    unfold target
    linarith [congrArg (fun t => (ρ-1)*t) h.2.2.1]
  have hR := hu.trans_lt constants.2.2.2.1
  rcases le_or_gt (m.A+ρ*m.P) (target n (bestSteps n) ρ) with h|h
  · have ht := m.cuts.positive hl (show ρ ≤ 1.41 by linarith [crit_range.2])
    have hr := m.retained_nonneg hl
    have bound : m.retained ρ + trimPay ρ m.removed ≤
        (2*ρ-√3)*((bestSteps n:ℝ)-m.b) := by
      rw [m.split_cost] at h
      unfold target at h
      unfold Mesh.retained
      linarith
    have hb : m.b=bestSteps n := by
      by_contra he
      have hc := at_critical m hn he hl hR h
      have hb' : m.b < bestSteps n := by
        by_contra! hg
        have hi : (bestSteps n : ℝ) < m.b := by exact_mod_cast lt_of_le_of_ne hg (Ne.symm he)
        have hm := mul_neg_of_pos_of_neg (by linarith [rt3_bounds.2] : 0 < 2*ρ-√3)
          (sub_neg.mpr hi)
        linarith [hr.1,hr.2,ht.1]
      have hs : bestSteps n=threshold n+1 := by rw [bestSteps,ite_eq_left hx]
      have hb'' : m.b < threshold n := by
        by_contra! hg
        exact hc.not_ge (m.missing_step hx (by omega) hf).1
      have hc' : (m.b:ℝ)+1 ≤ threshold n := by exact_mod_cast hb''
      have hd := (strict (show (1:ℝ) ≤ (threshold n:ℝ)-m.b by linarith)
        (hp hb'' hc.le)).1
      have hu' : 2*ρ-√3 ≤ 0.81 := by linarith [constants.2.2.2.2]
      have hq : (bestSteps n:ℝ)=(threshold n:ℝ)+1 := by exact_mod_cast hs
      have hh := mul_le_mul_of_nonneg_right hu'
        (show 0 ≤ (bestSteps n:ℝ)-m.b by linarith)
      linarith [hr.2,ht.1]
    rw [hb,sub_self,mul_zero] at bound
    have hv := ht.2 (by linarith [hr.1,hr.2])
    have hw := m.split_cost 1
    have hz : trimPay 1 m.removed=0 := by simp [hv,trimPay,areaSum,stretchSum]
    have hh : m.Sharp (bestSteps n) := by
      apply (certificate_theorem hn m).2.mp
      rw [hb,hz] at hw
      unfold Mesh.retained at hr bound
      unfold candidate alpha
      unfold target at hw
      linarith [hr.1,hr.2,ht.1]
    exact ⟨(hback hh).ge,fun _ => hh,hback⟩
  exact ⟨h.le,fun he => False.elim (h.ne' he),hback⟩

end GroemerDisks.Defects
end
#print axioms GroemerDisks.Defects.constants
#print axioms GroemerDisks.Defects.central_le
#print axioms GroemerDisks.Defects.ring_le
#print axioms GroemerDisks.Defects.pairing
#print axioms GroemerDisks.Defects.mixed
#print axioms GroemerDisks.Defects.sum_rows
#print axioms GroemerDisks.Defects.total
#print axioms GroemerDisks.Defects.ring_price
#print axioms GroemerDisks.Defects.strict
#print axioms GroemerDisks.Defects.one_step
#print axioms GroemerDisks.Defects.at_critical
#print axioms GroemerDisks.Defects.interval

-- critical/lean/Endpoint.lean
noncomputable section
namespace GroemerDisks.Endpoint
open Real
set_option maxHeartbeats 3000000

def tau : ℝ := π/3
def rate : ℝ := 2.605085
def extra : ℝ := 0.094915

theorem constants : 1.04716 < tau ∧ 1.366 < critical ∧ rate+extra=2.7 ∧
    1 < 1.022*tau ∧ 1 < 0.956*tau ∧ 1.5 < 1.96*tau-0.516 ∧
    3 < 2.7*tau-0.896+1.022*tau := by
  unfold tau critical rate extra
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith [pi_gt_d4,rt3_bounds.1]

/-- Induction through a node at which a positive unit of charge remains.
The two nonnegative counts measure lost steps and extra child components. -/
theorem propagate {m n b r x loss split : ℕ}
    (hr : 1 ≤ r) (hn : n ≤ b+m) (hc : 12*m ≤ cap x)
    (hs : x+6+loss+split ≤ b+r) (ht : cap (b+r-1) < 12*n) :
    loss=0 ∧ split=0 ∧ x+6=b+r ∧ (1 ≤ x → cap (x-1) < 12*m) := by
  have h := tight_peel hr hn hc (by omega) ht
  exact ⟨by omega,by omega,h⟩

/-- Each central radial edge requires a fan triangle in excess of three. -/
theorem fan_count (degrees : List (ℕ × ℕ))
    (h : ∀ v ∈ degrees, v.1+3 ≤ v.2) :
    (degrees.map (fun v => v.1-3)).sum ≤ (degrees.map (fun v => v.2-6)).sum := by
  induction degrees with
  | nil => simp
  | cons f fs ih =>
    have hf := h f List.mem_cons_self
    have hi := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- The marked endpoint is on the same side of the weighted accounting in
both triangles. Its two deviations add. All transfers on the base cancel. -/
theorem marked_pair {u v A B X Y p q r s W : ℝ}
    (hj : rate*A-extra*Y+p+q-W ≤ u)
    (hi : -rate*B-extra*X-r-s+W ≤ v) :
    rate*(A-B)-extra*(X+Y)+p+q-r-s ≤ u+v := by linarith

theorem marked_star {angles : List ℝ} (hl : angles.length=7) (hs : angles.sum=2*π) :
    (angles.map (fun a => extra*(tau-a))).sum = extra*tau := by
  have aux (l : List ℝ) :
      (l.map (fun a => extra*(tau-a))).sum=extra*(l.length*tau-l.sum) := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
                     push_cast
                     ring
  rw [aux,hl,hs]
  unfold tau
  push_cast
  ring

structure FaceCharge where
  surplus : ℝ
  work : ℝ
  give : List ℝ
  take : List ℝ
  penalty : ℝ
  certified : work + give.sum - take.sum - penalty ≤ surplus

theorem sum_faces (l : List FaceCharge) :
    (l.map FaceCharge.work).sum + (l.flatMap FaceCharge.give).sum -
    (l.flatMap FaceCharge.take).sum - (l.map FaceCharge.penalty).sum ≤
    (l.map FaceCharge.surplus).sum := by
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.sum_append]
    linarith [f.certified]

/-- Prices can be matched by permutation after appending unused credits.
No exterior or internal receipt can be spent twice. -/
structure Match (energy cost allowance : ℝ) where
  faces : List FaceCharge
  exterior : List ℝ
  unused : List ℝ
  balance : ((faces.flatMap FaceCharge.give) ++ exterior).Perm
    ((faces.flatMap FaceCharge.take) ++ unused)
  left : 0 ≤ unused.sum
  work : cost ≤ (faces.map FaceCharge.work).sum
  loss : (faces.map FaceCharge.penalty).sum ≤ allowance
  area : (faces.map FaceCharge.surplus).sum+exterior.sum ≤ energy

theorem cancel {E c d : ℝ} (m : Match E c d) : c-d ≤ E := by
  have h := m.balance.sum_eq
  rw [List.sum_append, List.sum_append] at h
  linarith [m.left,m.work,m.loss,m.area,sum_faces m.faces]

inductive Evidence (E j : ℝ) : Prop where
  | unit (m : Match E (0.956*tau*(j+1)) 0)
  | many (k h : ℝ) (hk : 2 ≤ k) (hh : h ≤ k) (hj : k ≤ j)
      (m : Match E (1.96*tau*k+1.022*tau*(j-k)) (0.516*h))
  | simple (m : Match E (1.96*tau+1.022*tau*(j-1)) 0)
  | marked (hj : 2 ≤ j)
      (m : Match E ((rate+extra)*tau+1.022*tau*(j-1)) (2*0.448))

theorem exceeds {E j : ℝ} (hj : 1 ≤ j) (hp : Evidence E j) : j+1 < E := by
  obtain ⟨ha,_,hc,hd,he,hf,hg⟩ := constants
  cases hp with
  | unit m =>
    have ho := mul_lt_mul_of_pos_right he (show 0 < j+1 by linarith)
    linarith [cancel m]
  | many k h hk hh hjk m =>
    have ho := mul_lt_mul_of_pos_right hf (show 0 < k by linarith)
    have ht := mul_le_mul_of_nonneg_right hd.le (sub_nonneg.mpr hjk)
    linarith [cancel m]
  | simple m =>
    have ht := mul_le_mul_of_nonneg_right hd.le (sub_nonneg.mpr hj)
    linarith [cancel m]
  | marked h m =>
    have ht := mul_le_mul_of_nonneg_right hd.le (sub_nonneg.mpr h)
    have H := cancel m
    rw [hc] at H
    linarith

variable {n : ℕ} (m : Mesh n)

/-- The geometric input to the comparison. It is needed only for a
shortened walk competitive at the critical parameter. -/
def Input := m.b < threshold n →
    m.A+critical*m.P ≤ target n (bestSteps n) critical →
    Evidence (m.retained critical) ((threshold n:ℝ)-m.b)

theorem short (hx : Exceptional n (threshold n)) (hp : Input m)
    (hb : m.b < threshold n) :
    target n (bestSteps n) critical < m.A+critical*m.P := by
  by_contra! he
  have hj : (m.b:ℝ)+1 ≤ threshold n := by exact_mod_cast hb
  have hh := exceeds (by linarith : (1:ℝ) ≤ (threshold n:ℝ)-m.b) (hp hb he)
  have hs : bestSteps n=threshold n+1 := by rw [bestSteps,ite_eq_left hx]
  have ht := m.cuts.positive crit_range.1.le (show critical ≤ 1.41 by linarith [crit_range.2])
  rw [m.split_cost,hs] at he
  unfold target at he
  unfold Mesh.retained at hh
  unfold critical at *
  push_cast at he
  linarith [ht.1]

def Corner := m.b=threshold n ∧ m.retained critical=0 ∧
    ∃ f, m.removed=[f] ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2

theorem endpoint (hn : 2 ≤ n) (hx : Exceptional n (threshold n))
    (hp : Input m) (hf : m.HasFan) :
    target n (bestSteps n) critical ≤ m.A+critical*m.P ∧
    (m.A+critical*m.P=target n (bestSteps n) critical →
     m.Sharp (bestSteps n) ∨ Corner m) := by
  rcases lt_trichotomy m.b (threshold n) with hb|hb|hb
  · have h := short m hx hp hb
    exact ⟨h.le,fun he => False.elim (h.ne' he)⟩
  · have h := m.missing_step hx hb hf
    exact ⟨h.1, fun he => Or.inr ⟨hb,h.2 he⟩⟩
  have hs : bestSteps n=threshold n+1 := by rw [bestSteps,ite_eq_left hx]
  have hb' : (bestSteps n:ℝ) ≤ m.b := by exact_mod_cast (show bestSteps n ≤ m.b by omega)
  have ht := m.cuts.positive crit_range.1.le (show critical ≤ 1.41 by linarith [crit_range.2])
  have hr := m.retained_nonneg crit_range.1.le
  have hw : m.A+critical*m.P = target n (bestSteps n) critical +
      ((m.b:ℝ)-bestSteps n) + m.retained critical+trimPay critical m.removed := by
    rw [m.split_cost]
    unfold target Mesh.retained critical
    ring
  refine ⟨by linarith [hr.1,hr.2,ht.1],fun he => Or.inl ?_⟩
  have heq : (m.b:ℝ)=bestSteps n := by linarith [hr.1,hr.2,ht.1]
  have hv := ht.2 (by linarith [hr.1,hr.2])
  have hz : trimPay 1 m.removed=0 := by simp [hv,trimPay,areaSum,stretchSum]
  have hw' := m.split_cost 1
  rw [show m.b=bestSteps n by exact_mod_cast heq,hz] at hw'
  apply (certificate_theorem hn m).2.mp
  have h0 : m.retained 1=0 := by linarith [hr.1,hr.2,ht.1]
  unfold Mesh.retained at h0
  unfold candidate alpha
  unfold target at hw'
  linarith

theorem cut_cost {f : Face} (ha : f.x=2*π/3) (hb : f.b=2) (hc : f.c=2) :
    trimPay critical [f]=1 := by
  have hx : f.x=π-π/3 := by rw [ha];ring
  have h := f.coslaw
  rw [hb,hc,hx,cos_pi_sub,cos_pi_div_three] at h
  have hl : f.a=2*√3 := by nlinarith [f.a2,rt3_bounds.1,rt3_sq]
  simp only [trimPay,areaSum,stretchSum,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Face.area,Face.stretch,hx,hb,hc,hl,sin_pi_sub,sin_pi_div_three,critical]
  linarith [rt3_sq]

theorem exact_at_endpoint (hn : 2 ≤ n) (hx : Exceptional n (threshold n))
    (hp : Input m) (hf : m.HasFan) :
    target n (bestSteps n) critical ≤ m.A+critical*m.P ∧
    (m.A+critical*m.P=target n (bestSteps n) critical ↔
      m.Sharp (bestSteps n) ∨ Corner m) := by
  obtain ⟨hl,he⟩ := endpoint m hn hx hp hf
  refine ⟨hl,he,?_⟩
  rintro (hs|⟨hb,hr,f,hf',ha,hb',hc⟩)
  · have ht := (certificate_theorem hn m).2.mpr hs
    unfold candidate alpha at ht
    unfold target
    linarith [congrArg (fun t => (critical-1)*t) hs.2.2.1]
  · have hk : bestSteps n=m.b+1 := by rw [bestSteps,ite_eq_left hx,hb]
    rw [m.split_cost,hf',cut_cost ha hb' hc,hk]
    unfold Mesh.retained at hr
    unfold target critical at *
    push_cast
    linarith

theorem below (hn : 2 ≤ n) (hx : Exceptional n (threshold n))
    (hp : Input m) (hf : m.HasFan) {ρ : ℝ} (hl : 1 ≤ ρ) (hu : ρ < critical) :
    target n (bestSteps n) ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=target n (bestSteps n) ρ ↔ m.Sharp (bestSteps n)) := by
  have h1 := certificate_theorem hn m
  have hR := (endpoint m hn hx hp hf).1
  have heq (h : m.Sharp (bestSteps n)) : m.A+ρ*m.P=target n (bestSteps n) ρ := by
    have he := h1.2.mpr h
    unfold candidate alpha at he
    unfold target
    linarith [congrArg (fun t => (ρ-1)*t) h.2.2.1]
  by_cases ha : m.Sharp (bestSteps n)
  · exact ⟨(heq ha).ge,fun _ => ha,heq⟩
  have h0 := lt_of_le_of_ne h1.1 (fun h => ha (h1.2.mp h.symm))
  have hi := mul_lt_mul_of_pos_left h0 (sub_pos.mpr hu)
  have hj := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hl)
  have h : target n (bestSteps n) ρ < m.A+ρ*m.P := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr crit_range.1.le)
    unfold candidate alpha at hi
    unfold target at hj ⊢
    linarith only [hi,hj]
  exact ⟨h.le,fun he => False.elim (h.ne' he),heq⟩

end GroemerDisks.Endpoint
end
#print axioms GroemerDisks.Endpoint.constants
#print axioms GroemerDisks.Endpoint.propagate
#print axioms GroemerDisks.Endpoint.fan_count
#print axioms GroemerDisks.Endpoint.marked_pair
#print axioms GroemerDisks.Endpoint.marked_star
#print axioms GroemerDisks.Endpoint.sum_faces
#print axioms GroemerDisks.Endpoint.cancel
#print axioms GroemerDisks.Endpoint.exceeds
#print axioms GroemerDisks.Endpoint.short
#print axioms GroemerDisks.Endpoint.endpoint
#print axioms GroemerDisks.Endpoint.cut_cost
#print axioms GroemerDisks.Endpoint.exact_at_endpoint
#print axioms GroemerDisks.Endpoint.below

-- branch/lean/Branch.lean
noncomputable section
namespace GroemerDisks.Branch
open Real Notch
set_option maxHeartbeats 4500000

def top : ℝ := 1.37
def slope : ℝ := 2*top-√3
def cut (ρ : ℝ) := √3-ρ*(4-2*√3)
def w : ℝ := cut top
def profile137 (v : ℝ) := 2*sin v-4*top*(1-cos (v/2))

theorem rt3 : (1.732050807:ℝ)<√3 ∧ (√3:ℝ)<1.732051 := by
  constructor <;> nlinarith [rt3_bounds.1,rt3_sq]

theorem numbers : critical < top ∧ 1 < slope ∧ slope < 1.008 ∧
    0.99787 < w ∧ w < 0.99788 := by
  unfold w cut slope top critical
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [rt3.1,rt3.2]

theorem at_corner : cut critical=1 := by
  unfold cut critical
  linarith [rt3_sq]

theorem third : profile137 (π/3)=w := by
  unfold profile137 w cut
  rw [show π/3/2=π/6 by ring,sin_pi_div_three,cos_pi_div_six]
  ring

theorem half : 0.39494 < profile137 (π/2) := by
  have h : (1.414213:ℝ)<√2 := by nlinarith [rt2_sq,rt2_bounds.1]
  unfold profile137 top
  rw [show π/2/2=π/4 by ring,sin_pi_div_two,cos_pi_div_four]
  linarith

theorem chord137 {x y a b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/2)
    (hy : 0 ≤ y) (hy' : y ≤ π/2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=1) : a*profile137 x+b*profile137 y ≤ profile137 (a*x+b*y) := by
  have hp := pi_pos
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show x ∈ Set.Icc (0:ℝ) π from ⟨hx,by linarith⟩)
    (show y ∈ Set.Icc (0:ℝ) π from ⟨hy,by linarith⟩) ha hb hs
  have h' := strictConcaveOn_cos_Icc.concaveOn.2
    (show x/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
    (show y/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩) ha hb hs
  simp only [smul_eq_mul] at h h'
  rw [show a*(x/2)+b*(y/2)=(a*x+b*y)/2 by ring] at h'
  unfold profile137
  linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ top by unfold top; norm_num),
    congrArg (fun t => top*t) hs]


theorem small {v : ℝ} (hv : 0 ≤ v) (hu : scale*v ≤ 1) :
    w*(scale*v) ≤ profile137 v := by
  have hp := pi_pos
  have h := chord137 (x:=0) le_rfl (by linarith) (y:=π/3) (by linarith)
    (by linarith) (sub_nonneg.mpr hu) (mul_nonneg scale_pos.le hv) (by ring)
  rw [mul_zero,zero_add,rescale,third,show profile137 0=0 by simp [profile137]] at h
  linarith

theorem large {v : ℝ} (hu : 1 ≤ scale*v) (hv : scale*v ≤ 1.5) :
    0.39494 < profile137 v ∧ w-1.206*(scale*v-1) ≤ profile137 v := by
  have hp := pi_pos
  have hw := numbers.2.2.2
  have ht := chord137 (x:=π/3) (by linarith) (by linarith) (y:=π/2) (by linarith) le_rfl
    (show 0 ≤ 3-2*(scale*v) by linarith) (show 0 ≤ 2*(scale*v-1) by linarith) (by ring)
  rw [third,show (3-2*(scale*v))*(π/3)+2*(scale*v-1)*(π/2) = v by linarith [rescale v]] at ht
  have hl := mul_le_mul_of_nonneg_left half.le (show 0 ≤ 2*(scale*v-1) by linarith)
  have hs := mul_le_mul_of_nonneg_left hw.1.le (show 0 ≤ 3-2*(scale*v) by linarith)
  have hb := mul_le_mul_of_nonneg_right hw.2.le (show 0 ≤ 2*(scale*v-1) by linarith)
  refine ⟨?_, by linarith⟩
  rcases hv.eq_or_lt with he | h
  · rw [he] at ht; linarith [half]
  linarith

def fee (f : Face) := f.area-top*f.stretch
variable (f : Face)

theorem basic (hx : π/2 ≤ f.x) : f.factor*profile137 (π-f.x) ≤ fee f := by
  have hh : f.stretch ≤ f.b*f.c*(1-cos ((π-f.x)/2)) := by
    unfold Face.stretch
    linarith [f.base hx,mul_nonneg (show 0 ≤ f.b*f.c-(f.b+f.c) by nlinarith [f.b2,f.c2])
      (sub_nonneg.mpr (cos_le_one ((π-f.x)/2)))]
  unfold Face.factor profile137 fee Face.area
  rw [sin_pi_sub]
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ top by unfold top; norm_num)]

theorem low_price (hx : π/2 ≤ f.x) (hu : f.span ≤ 1) :
    f.factor*(w*f.span) ≤ fee f ∧ w*f.span ≤ fee f := by
  have h := (mul_le_mul_of_nonneg_left (small (sub_nonneg.mpr f.xpi.le) hu)
    (show 0 ≤ f.factor by linarith [f.factor_ge])).trans (basic f hx)
  change f.factor*(w*f.span) ≤ fee f at h
  exact ⟨h,by linarith [mul_le_mul_of_nonneg_right f.factor_ge (mul_nonneg (show 0 ≤ w by linarith [numbers.2.2.2.1]) f.span_pos.le)]⟩

theorem high_price (hx : π/2 ≤ f.x) (hu : 1 ≤ f.span) :
    0.39494*f.factor < fee f ∧ 0.39494 < fee f ∧
    w-1.206*(f.span-1) ≤ fee f ∧
    f.factor*(w-1.206*(f.span-1)) ≤ fee f := by
  obtain ⟨ha,hb⟩ := large (v:=π-f.x) hu (f.span_max hx)
  have hp : 0 < f.factor := by linarith [f.factor_ge]
  have ht := basic f hx
  change w-1.206*(f.span-1) ≤ profile137 (π-f.x) at hb
  have hh := mul_lt_mul_of_pos_left ha hp
  refine ⟨by linarith,by linarith [f.factor_ge],?_,(mul_le_mul_of_nonneg_left hb hp.le).trans ht⟩
  linarith [mul_le_mul_of_nonneg_right f.factor_ge (show 0 ≤ profile137 (π-f.x) by linarith)]

theorem fee_pos (hx : π/2 ≤ f.x) : 0 < fee f := by
  rcases le_total f.span 1 with h|h
  · exact lt_of_lt_of_le (mul_pos (by linarith [numbers.2.2.2.1]) f.span_pos) (low_price f hx h).2
  linarith [(high_price f hx h).2.1]

theorem growth (hx : π/2 ≤ f.x) (hu : 1 ≤ f.span) (hc : fee f < 0.44) :
    0.56 ≤ scale*f.z := by
  have h := high_price f hx hu
  have hs : 1.46 < f.span := by linarith [h.2.2.1,numbers.2.2.2.1]
  have hk : f.factor < 1.12 := by linarith [h.1]
  unfold Face.factor at hk
  have hb : f.b < 2.24 := by nlinarith [f.c2,f.b2]
  by_contra! hz
  have hz' : f.z < 0.59 := by
    linarith [rescale f.z,mul_lt_mul_of_pos_right hz pi_pos,pi_lt_d2]
  have hy : π/4 ≤ f.y := by
    unfold Face.span at hs
    have ht := mul_lt_mul_of_pos_right hs pi_pos
    linarith [rescale (π-f.x),f.sum,pi_pos,mul_lt_mul_of_pos_right hz pi_pos,rescale f.z]
  have hsin := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos] : -(π/2) ≤ π/4) f.yacute.le hy
  rw [sin_pi_div_four] at hsin
  have hby := mul_le_mul_of_nonneg_left (show 0.707 ≤ sin f.y by linarith [rt2_bounds.1]) f.hd.le
  have hcz := mul_le_mul_of_nonneg_left (show sin f.z ≤ 0.59 by linarith [sin_le f.hz.le]) f.hd.le
  unfold Face.b at hb
  linarith [f.short]


def totalFees (fs : List Face) := (fs.map fee).sum

theorem fees_eq (fs : List Face) : trimPay top fs = totalFees fs := by
  induction fs with
  | nil => simp [trimPay,areaSum,stretchSum,totalFees]
  | cons f fs ih =>
    simp only [trimPay,areaSum,stretchSum,totalFees,List.map_cons,List.sum_cons,fee] at *
    linarith

theorem budget137 {fs : List Face} (hw : wide fs) :
    0 ≤ totalFees fs ∧ (totalFees fs ≤ 0 → fs=[]) ∧
    (totalFees fs ≤ 0.315 → 0.997*widths fs ≤ totalFees fs) ∧
    ∀ t ∈ fs, fee t ≤ totalFees fs := by
  induction fs with
  | nil => simp [totalFees,widths]
  | cons f fs ih =>
    have hx := hw f List.mem_cons_self
    obtain ⟨hp,_,hm,ht⟩ := ih (fun t h => hw t (List.mem_cons_of_mem _ h))
    have hf := fee_pos f hx
    rw [show totalFees (f::fs)=fee f+totalFees fs by simp [totalFees],
        show widths (f::fs)=f.span+widths fs by simp [widths]]
    refine ⟨by linarith,fun _ => by exfalso; linarith,fun h => ?_,fun t h => ?_⟩
    · have hu : f.span ≤ 1 := by
        by_contra! he
        linarith [(high_price f hx he.le).2.1]
      have hsmall := mul_le_mul_of_nonneg_right numbers.2.2.2.1.le f.span_pos.le
      linarith [(low_price f hx hu).2,hm (by linarith)]
    rcases List.mem_cons.mp h with rfl|he
    · linarith
    linarith [ht t he]

structure AngleData (m : ℕ) (u g E : ℝ) : Prop where
  count : 4 ≤ m
  nonneg : 0 ≤ E
  coarse : 4*alpha*((m:ℝ)-3-u+g) ≤ E
  fine : E ≤ 0.603 → 1.21*|(m:ℝ)-3-u+g| ≤ E

theorem expensive {f : Face} {fs : List Face} {g E : ℝ} {m : ℕ}
    (h : History f fs g) (ha : AngleData m f.span g E)
    (ht : E+fee f+totalFees fs ≤ w) (hu : 1 < f.span) : False := by
  obtain ⟨hs,_,hw,hh⟩ := budget137 h.other
  obtain ⟨hf,hc,hl,hf'⟩ := high_price f h.created hu.le
  have he := ha.nonneg
  have hup := numbers.2.2.2.2
  have hlo := numbers.2.2.2.1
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
    have hu' : 1.34 < f.span := by
      by_contra! hu'
      have hi := mul_le_mul_of_nonneg_left (show 0.587 ≤ w-1.206*(f.span-1) by linarith)
        (show 0 ≤ f.factor by linarith)
      linarith
    have hd := hw (by linarith)
    linarith [h.upper]
  have hk : 1.414 < f.factor := by linarith [t.base2 htx,rt2_bounds.1]
  have ht' : fee t < 0.44 := by linarith
  have hz' := growth t htx hz ht'
  linarith [f.span_max h.created,(high_price t htx hz).2.1]

theorem equality {f : Face} {fs : List Face} {g E : ℝ} {m : ℕ}
    (h : History f fs g) (ha : AngleData m f.span g E)
    (ht : E+trimPay top (f::fs) ≤ w) :
    E=0 ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2 ∧ g=0 ∧ fs=[] ∧ m=4 ∧
    trimPay top (f::fs)=w := by
  have ht' : trimPay top (f::fs)=fee f+totalFees fs := by rw [fees_eq];simp [totalFees]
  rw [ht'] at ht ⊢
  rcases le_or_gt f.span 1 with hu|hu
  · obtain ⟨hs,hz,_,_⟩ := budget137 h.other
    obtain ⟨hf,hf'⟩ := low_price f h.created hu
    have hp := h.lower
    have hn : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast ha.count
    have hl : 1.06*((m:ℝ)-3-f.span+g) ≤ E :=
      (mul_le_mul_of_nonneg_right (show 1.06 ≤ 4*alpha by unfold alpha; linarith [rt3_bounds.2])
        (show 0 ≤ (m:ℝ)-3-f.span+g by linarith)).trans ha.coarse
    have hs' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-w by linarith [numbers.2.2.2.2])
    have hv : f.span=1 := by linarith
    have hm : (m:ℝ)=4 := by linarith
    have hx : f.x=2*π/3 := by
      have hr := rescale (π-f.x)
      unfold Face.span at hv
      rw [hv] at hr
      linarith
    rw [hv,mul_one] at hf hf'
    have hk : f.factor ≤ 1 := by
      apply le_of_mul_le_mul_right _ (show 0 < w by linarith [numbers.2.2.2.1])
      linarith
    unfold Face.factor at hk
    have hb : f.b=2 := by nlinarith [f.c2,f.b2]
    exact ⟨by linarith,hx,hb,by linarith [f.cb,f.c2],by linarith,hz (by linarith),
      by exact_mod_cast hm,by linarith⟩
  exact (expensive h ha (by linarith) hu).elim

structure Fan137 (cuts : List Face) (E : ℝ) (m : ℕ) (d : ℝ) : Prop where
  count : 4 ≤ m
  trace : Trace cuts d
  coarse : 4*alpha*((m:ℝ)-3+d) ≤ E
  fine : E ≤ 0.603 → 1.16*(π/3)*|(m:ℝ)-3+d| ≤ E

theorem Fan137.rigid {cuts E m d} (h : Fan137 cuts E m d) (hw : wide cuts)
    (he : 0 ≤ E) (ht : E+trimPay top cuts ≤ w) :
    E=0 ∧ m=4 ∧ d= -1 ∧ trimPay top cuts=w ∧
    ∃ f, cuts=[f] ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2 := by
  have ha := h.coarse
  have hn : (4:ℝ) ≤ m := by exact_mod_cast h.count
  rcases h.trace with hg|⟨f,fs,g,hp,hs,hg⟩
  · have hb := mul_le_mul_of_nonneg_left (show 1 ≤ (m:ℝ)-3+d by linarith)
      (show 0 ≤ 4*alpha by linarith [alpha_pos])
    rw [fees_eq] at ht
    unfold alpha at ha hb
    exfalso
    linarith [(budget137 hw).1,numbers.2.2.2.2,rt3_bounds.2]
  have hm : wide (f::fs) := fun t hh => hw t (hp.mem_iff.mpr hh)
  have hh : History f fs g := ⟨hm f List.mem_cons_self,
    fun t hh => hm t (List.mem_cons_of_mem _ hh),hs.bounds.1,hs.bounds.2.1,hs.bounds.2.2⟩
  have hc : AngleData m f.span g E := by
    have hi : (m:ℝ)-3-f.span+g=(m:ℝ)-3+d := by linarith
    refine ⟨h.count,he,by rw [hi]; exact ha,fun hx => ?_⟩
    rw [hi]
    exact (mul_le_mul_of_nonneg_right (show 1.21 ≤ 1.16*(π/3) by linarith [pi_gt_d2])
      (abs_nonneg _)).trans (h.fine hx)
  have hb : trimPay top cuts=trimPay top (f::fs) := by
    rw [fees_eq,fees_eq]; exact (hp.map fee).sum_eq
  rw [hb] at ht ⊢
  obtain ⟨h0,hx,hb',hc',hg',hf,hm',ht'⟩ := equality hh hc ht
  have hu : f.span=1 := by unfold Face.span;rw [hx];linarith [scale_pi]
  rw [hf] at hp
  exact ⟨h0,hm',by linarith,ht',f,List.perm_singleton.mp hp,hx,hb',hc'⟩


open Endpoint

/-- Combinatorial alternatives for short walks after paying all cuts.
A restored triangle increases the step deficit by one and its cost by slope. -/
inductive Payment (E j : ℝ) : Prop where
  | unit (v : Match E (0.963*tau*(j+1)) 0)
  | root (k : ℝ) (hk : 1 ≤ k) (hj : k ≤ j)
      (v : Match E (1.92*tau*k+1.022*tau*(j-k)) 0)
  | several (m : ℝ) (hm : 2 ≤ m)
      (v : Match E (1.022*tau*j+1.4*tau*m) (0.988*m))
  | reserve (v : Match E (1.022*tau*j+0.94) 0)
  | many (k h : ℝ) (hk : 2 ≤ k) (hh : h ≤ k) (hj : k ≤ j)
      (v : Match E (1.96*tau*k+1.022*tau*(j-k)) (0.516*h))
  | simple (v : Match E (1.96*tau+1.022*tau*(j-1)) 0)
  | marked (hj : 2 ≤ j) (v : Match E (2.7*tau+1.022*tau*(j-1)) (2*0.441))

theorem prices : slope+0.0004 < 0.963*tau ∧ slope+0.062 < 1.022*tau ∧
    slope+1.002 < 1.92*tau ∧ 0.478 < 1.4*tau-0.988 ∧
    slope+0.52 < 1.96*tau-0.516 ∧ 2*slope+w+0.0015 < 2.7*tau+1.022*tau-0.882 := by
  have ht : (1.04716:ℝ) < tau := Endpoint.constants.1
  have h := numbers.2.2.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith [numbers.2.2.2.2]

theorem over {E j : ℝ} (hj : 1 ≤ j) (hp : Payment E j) : slope*j+w+0.0015 < E := by
  obtain ⟨hs,hl,hc,ha,hh,hm⟩ := prices
  have hw := numbers.2.2.2.2
  have hx := numbers.2.1
  cases hp with
  | unit v =>
    have h := mul_lt_mul_of_pos_right hs (show 0 < j+1 by linarith)
    linarith [cancel v]
  | root k hk hjk v =>
    have h := mul_lt_mul_of_pos_right hc (show 0 < k by linarith)
    have h' := mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr hjk)
    linarith [cancel v]
  | several m h v =>
    have h1 := mul_lt_mul_of_pos_right ha (show 0 < m by linarith)
    have h2 := mul_lt_mul_of_pos_right hl (show 0 < j by linarith)
    linarith [cancel v]
  | reserve v =>
    have h := mul_lt_mul_of_pos_right hl (show 0 < j by linarith)
    linarith [cancel v]
  | many k r hk hr hjk v =>
    have h1 := mul_lt_mul_of_pos_right hh (show 0 < k by linarith)
    have h2 := mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr hjk)
    linarith [cancel v]
  | simple v =>
    have h := mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr hj)
    have ht : (0:ℝ) < tau := by linarith [Endpoint.constants.1]
    linarith [cancel v]
  | marked h v =>
    have ht := mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr h)
    linarith [cancel v]

theorem restoration {E j : ℝ} (hj : 1 ≤ j)
    (hp : Payment E j ∨ Payment (E+slope) (j+1)) : slope*j+w+0.0015 < E := by
  rcases hp with h|h
  · exact over hj h
  linarith [over (by linarith : 1 ≤ j+1) h]

variable {n : ℕ} (m : Mesh n)
def benchmark (n : ℕ) (ρ : ℝ) := target n (threshold n) ρ+cut ρ
def energy (ρ : ℝ) := m.retained ρ+trimPay ρ m.removed
def deficit := (threshold n:ℝ)-m.b

def HasPayments (ρ : ℝ) := m.b < threshold n → m.A+ρ*m.P ≤ benchmark n ρ+0.0015 →
    Payment (energy m ρ) (deficit m) ∨ Payment (energy m ρ+slope) (deficit m+1)

def HasSector := m.b=threshold n → m.retained 1+trimPay top m.removed ≤ w →
    ∃ k d, Fan137 m.removed (m.retained 1) k d

theorem split : m.A+top*m.P-benchmark n top=energy m top-slope*deficit m-w := by
  rw [m.split_cost]
  unfold benchmark target energy Mesh.retained slope deficit w
  ring

theorem short_walk {ρ : ℝ} (hu : ρ ≤ top) (hp : HasPayments m ρ)
    (hb : m.b < threshold n) : benchmark n ρ+0.0015 < m.A+ρ*m.P := by
  by_contra! he
  have hj : (m.b:ℝ)+1 ≤ threshold n := by exact_mod_cast hb
  have hd : 1 ≤ deficit m := by unfold deficit; linarith
  have h := restoration hd (hp hb he)
  have h1 : 0 ≤ (top-ρ)*(2*deficit m-(4-2*√3)) :=
    mul_nonneg (sub_nonneg.mpr hu) (by linarith [rt3.1])
  have h2 : m.A+ρ*m.P-benchmark n ρ=energy m ρ-(2*ρ-√3)*deficit m-cut ρ := by
    rw [m.split_cost]
    unfold benchmark target energy Mesh.retained deficit
    ring
  unfold slope w cut at h
  unfold cut at h2
  linarith only [h,h1,h2,he]

theorem cut_price {f : Face} (ha : f.x=2*π/3) (hb : f.b=2) (hc : f.c=2) (ρ : ℝ) :
    trimPay ρ [f]=cut ρ := by
  have hx : f.x=π-π/3 := by rw [ha];ring
  have h := f.coslaw
  rw [hb,hc,hx,cos_pi_sub,cos_pi_div_three] at h
  have hl : f.a=2*√3 := by nlinarith [f.a2,rt3_bounds.1,rt3_sq]
  simp only [trimPay,areaSum,stretchSum,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Face.area,Face.stretch,hx,hb,hc,hl,sin_pi_sub,sin_pi_div_three,cut]
  ring

theorem corner_price (hh : Endpoint.Corner m) (ρ : ℝ) :
    m.A+ρ*m.P=benchmark n ρ := by
  obtain ⟨hb,hr,f,hf,ha,hb',hc⟩ := hh
  have he := m.retained_nonneg crit_range.1.le
  have hz : m.retained 1=0 := by linarith [he.1,he.2]
  unfold Mesh.retained at hr hz
  have hw : m.rimExcess=0 := by
    have ht : (critical-1)*m.rimExcess=0 := by linarith
    exact (mul_eq_zero.mp ht).resolve_left (by linarith [crit_range.1])
  rw [m.split_cost,hf,cut_price ha hb' hc,hb,hw]
  unfold benchmark
  rw [hw] at hz
  linarith

theorem at_top (hp : HasPayments m top) (hf : HasSector m) :
    benchmark n top ≤ m.A+top*m.P ∧
    (m.A+top*m.P=benchmark n top ↔ Endpoint.Corner m) := by
  have h1 : (1:ℝ) ≤ top := by unfold top; norm_num
  have he := m.retained_nonneg h1
  have ht := m.cuts.positive h1 (by unfold top; norm_num)
  have hu : m.A+top*m.P ≤ benchmark n top → Endpoint.Corner m := by
    intro hu
    have hw := split m
    have hb : m.b=threshold n := by
      rcases lt_trichotomy m.b (threshold n) with h|h|h
      · exfalso; linarith [short_walk m le_rfl hp h]
      · exact h
      have hn : (threshold n:ℝ)+1 ≤ m.b := by exact_mod_cast h
      have hl : slope*deficit m ≤ slope*(-1) :=
        mul_le_mul_of_nonneg_left (by unfold deficit;linarith) (by linarith [numbers.2.1])
      unfold energy at hw
      linarith [numbers.2.1,numbers.2.2.2.2,he.1,he.2,ht.1]
    have hz : deficit m=0 := by simp [deficit,hb]
    rw [hz,mul_zero] at hw
    unfold energy at hw
    have hs : m.retained 1+trimPay top m.removed ≤ w := by linarith [he.2]
    obtain ⟨k,d,h⟩ := hf hb hs
    obtain ⟨h0,_,_,hc,hh⟩ := h.rigid m.cuts.wide he.1 hs
    have hc' := m.retained_nonneg crit_range.1.le
    have hm := mul_le_mul_of_nonneg_right (sub_nonneg.mpr numbers.1.le)
      (show 0 ≤ m.rimExcess from sub_nonneg.mpr (border_min m.paved.lengths).1)
    refine ⟨hb,?_,hh⟩
    unfold Mesh.retained at *
    linarith [hc'.2]
  refine ⟨?_,fun h => hu h.le,fun h => corner_price m h top⟩
  rcases le_or_gt (m.A+top*m.P) (benchmark n top) with h|h
  · exact (corner_price m (hu h) top).ge
  exact h.le

theorem at_R (hx : Exceptional n (threshold n)) (hi : HasPayments m critical)
    (hf : m.HasFan) : benchmark n critical ≤ m.A+critical*m.P := by
  rcases lt_trichotomy m.b (threshold n) with hb|hb|hb
  · linarith [short_walk m numbers.1.le hi hb]
  · have h := (m.missing_step hx hb hf).1
    have hs : bestSteps n=threshold n+1 := by rw [bestSteps,ite_eq_left hx]
    rw [hs] at h
    unfold benchmark
    rw [at_corner]
    unfold target critical at *
    push_cast at h
    linarith
  have hs : (threshold n:ℝ)+1 ≤ m.b := by exact_mod_cast hb
  have he := m.retained_nonneg crit_range.1.le
  have ht := m.cuts.positive crit_range.1.le (show critical ≤ 1.41 by linarith [crit_range.2])
  rw [m.split_cost]
  unfold benchmark
  rw [at_corner]
  unfold Mesh.retained at he
  unfold target critical at *
  linarith [he.1,he.2,ht.1]

theorem interval (hx : Exceptional n (threshold n))
    (hi : HasPayments m critical) (h0 : m.HasFan) (hp : HasPayments m top) (hf : HasSector m)
    {ρ : ℝ} (hR : critical < ρ) (ht : ρ ≤ top) :
    benchmark n ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=benchmark n ρ ↔ Endpoint.Corner m) := by
  have hr := at_R m hx hi h0
  by_cases e : Endpoint.Corner m
  · exact ⟨(corner_price m e ρ).ge,fun _ => e,fun _ => corner_price m e ρ⟩
  have h := at_top m hp hf
  have hh : benchmark n top < m.A+top*m.P :=
    lt_of_le_of_ne h.1 (fun he => e (h.2.mp he.symm))
  have hi' := mul_lt_mul_of_pos_left hh (sub_pos.mpr hR)
  have hj := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht)
  have hs : benchmark n ρ < m.A+ρ*m.P := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr numbers.1.le)
    unfold benchmark target cut at hi' hj ⊢
    linarith only [hi',hj]
  exact ⟨hs.le,fun he => False.elim (hs.ne' he),fun ec => False.elim (e ec)⟩

end GroemerDisks.Branch
end
#print axioms GroemerDisks.Branch.rt3
#print axioms GroemerDisks.Branch.numbers
#print axioms GroemerDisks.Branch.at_corner
#print axioms GroemerDisks.Branch.third
#print axioms GroemerDisks.Branch.half
#print axioms GroemerDisks.Branch.chord137
#print axioms GroemerDisks.Branch.small
#print axioms GroemerDisks.Branch.large
#print axioms GroemerDisks.Branch.basic
#print axioms GroemerDisks.Branch.low_price
#print axioms GroemerDisks.Branch.high_price
#print axioms GroemerDisks.Branch.fee_pos
#print axioms GroemerDisks.Branch.growth
#print axioms GroemerDisks.Branch.fees_eq
#print axioms GroemerDisks.Branch.budget137
#print axioms GroemerDisks.Branch.expensive
#print axioms GroemerDisks.Branch.equality
#print axioms GroemerDisks.Branch.Fan137.rigid
#print axioms GroemerDisks.Branch.prices
#print axioms GroemerDisks.Branch.over
#print axioms GroemerDisks.Branch.restoration
#print axioms GroemerDisks.Branch.split
#print axioms GroemerDisks.Branch.short_walk
#print axioms GroemerDisks.Branch.cut_price
#print axioms GroemerDisks.Branch.corner_price
#print axioms GroemerDisks.Branch.at_top
#print axioms GroemerDisks.Branch.at_R
#print axioms GroemerDisks.Branch.interval
