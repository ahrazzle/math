module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace GroemerDisks.Lattice
open Real
set_option maxHeartbeats 1600000

def gap : ℝ := 1+√3-√7
def limit : ℝ := √3 / (2*gap)
def delta (p : ℝ) := (4-2*√3)*p-√3
def rate (p : ℝ) := 2*p-√3

theorem roots : (1.73205:ℝ) < √3 ∧ (√3:ℝ) < 1.73206 ∧
    (2.64575:ℝ) < √7 ∧ (√7:ℝ) < 2.64576 := by
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h7 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  have a := Real.sqrt_nonneg 3
  have b := Real.sqrt_nonneg 7
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem constants : 0.086 < gap ∧ gap < 0.0864 ∧ 10 < limit ∧ limit < 10.04 := by
  obtain ⟨a,b,c,d⟩ := roots
  have x : (0.08629:ℝ) < gap := by unfold gap; linarith
  have y : gap < (0.08631:ℝ) := by unfold gap; linarith
  have h : 0 < 2*gap := by linarith
  unfold limit
  refine ⟨by linarith, by linarith, (lt_div_iff₀ h).2 ?_, (div_lt_iff₀ h).2 ?_⟩ <;> linarith

theorem tangent {u v l : ℝ} (hu : 3 ≤ u) (hv : 0 ≤ v)
    (hl : 0 ≤ l) (he : l^2=u^2+u*v+v^2) :
    (u-v)+√3*v-l < gap*(u-1) := by
  obtain ⟨a,b,c,d⟩ := roots
  have e : 0 ≤ (u-2*v)^2 := sq_nonneg _
  have t : 5*u+4*v ≤ 2*√7*l := by
    have h : (2*√7*l)^2 = 28*l^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
      ring
    have m := mul_nonneg (show (0:ℝ) ≤ 2*√7 by linarith) hl
    nlinarith
  have p := mul_le_mul_of_nonneg_right d.le hl
  have y := mul_le_mul_of_nonneg_right b.le hv
  have z := mul_le_mul_of_nonneg_right constants.1.le (show 0 ≤ u-1 by linarith)
  linarith only [p,y,z,t,hu,hv]

theorem primitive {u v : ℕ} {l : ℝ} (h : 1 ≤ v) (hv : v < u)
    (hl : 0 ≤ l) (he : l^2=(u:ℝ)^2+u*v+(v:ℝ)^2) :
    ((u:ℝ)-v)+√3*v-l ≤ gap*(u-1:ℝ) ∧
    (((u:ℝ)-v)+√3*v-l = gap*(u-1:ℝ) ↔ u=2 ∧ v=1) := by
  by_cases h3 : 3 ≤ u
  · have t := tangent (u:=u) (v:=v) (by exact_mod_cast h3) (by positivity) hl he
    exact ⟨t.le,iff_of_false t.ne (by omega)⟩
  have hu : u=2 := by omega
  have hv' : v=1 := by omega
  subst u v
  norm_num at he
  have e : l=√7 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7), roots.2.2.1]
  unfold gap
  norm_num
  constructor <;> linarith

theorem edge {p u d : ℝ} (hp : 0 < p) (ht : p ≤ limit) (hu : 1 < u)
    (hd : d ≤ gap*(u-1)) :
    0 ≤ √3*(u-1)-2*p*d ∧
    (√3*(u-1)-2*p*d = 0 ↔ p=limit ∧ d=gap*(u-1)) := by
  have g := constants.1
  have h : 0 < 2*gap := by linarith
  have e : limit * (2*gap)=√3 := div_mul_cancel₀ _ h.ne'
  have a := mul_nonneg (sub_nonneg.mpr ht) (mul_pos h (sub_pos.mpr hu)).le
  have b := mul_nonneg (show 0 ≤ 2*p by linarith) (sub_nonneg.mpr hd)
  have eq := congrArg (fun z : ℝ => z*(u-1)) e
  constructor
  · linarith only [a,b,eq]
  constructor
  · intro hz
    have ha : (limit-p)*(2*gap*(u-1))=0 := by linarith only [a,b,eq,hz]
    have hb : 2*p*(gap*(u-1)-d)=0 := by linarith only [a,b,eq,hz]
    have ha' := (mul_eq_zero.mp ha).resolve_right (mul_pos h (sub_pos.mpr hu)).ne'
    have hb' := (mul_eq_zero.mp hb).resolve_left (by linarith)
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    linarith only [eq]

theorem range {p : ℝ} (hp : 3 ≤ p) (hu : p ≤ limit) : 5*delta p < rate p := by
  unfold delta rate
  nlinarith [roots.1,constants.2.2.2]

theorem discard {p k L r s : ℝ} (hp : 3 ≤ p) (hu : p ≤ limit)
    (hd : 0 ≤ delta p) (hk : L < k) (hr : r-s ≤ 5*(k-L)) :
    rate p*L-delta p*s < rate p*k-delta p*r := by
  have x := mul_lt_mul_of_pos_right (range hp hu) (sub_pos.mpr hk)
  have y := mul_le_mul_of_nonneg_left hr hd
  linarith only [x,y]

theorem room {k r : ℝ} (hk : 480 ≤ k) (_hr : 0 ≤ r)
    (he : r^2 ≤ 2*k+5+(2*k+6)*r/5) :
    0 < k-2*r-18 ∧ 7*(2*r+12) < (k-2*r-18)^2 := by
  have h : r < 0.42*k := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r+0.02*k-1.2 by linarith)]
  have m : 0 ≤ k-480 := by linarith
  constructor
  · linarith
  nlinarith [sq_nonneg (k-480),
    mul_nonneg (show 0 ≤ k-2*r-18-(0.16*k-18) by linarith)
      (show 0 ≤ k-2*r-18+(0.16*k-18) by linarith)]

theorem sharp {p : ℝ} (hp : limit < p) :
    rate p < 6*delta p ∧ 3*delta p < rate p ∧ √3-2*p*gap < 0 := by
  have h : 0 < 2*gap := by linarith [constants.1]
  have e : limit * (2*gap)=√3 := div_mul_cancel₀ _ h.ne'
  have x := mul_lt_mul_of_pos_right hp h
  have a : 10 < p := lt_trans constants.2.2.1 hp
  unfold rate delta
  refine ⟨?_,?_,by linarith⟩ <;> nlinarith [roots.1, roots.2.1]

end GroemerDisks.Lattice
end
#print axioms GroemerDisks.Lattice.roots
#print axioms GroemerDisks.Lattice.constants
#print axioms GroemerDisks.Lattice.tangent
#print axioms GroemerDisks.Lattice.primitive
#print axioms GroemerDisks.Lattice.edge
#print axioms GroemerDisks.Lattice.range
#print axioms GroemerDisks.Lattice.discard
#print axioms GroemerDisks.Lattice.room
#print axioms GroemerDisks.Lattice.sharp
