import OddHulls.Kernel
import OddHulls.Transport

open Real MeasureTheory Polyhex
open scoped Pointwise
noncomputable section
namespace OddHulls
abbrev P := ℝ × ℝ
variable {k : ℕ}
def unit (a : ℝ) : P := (cos a, sin a)
def axis (i : I k) : P := unit (i.val * θ k + π/2)
def vec (i : I k) (a : ℝ) : P := a • axis i
lemma det_axis (i j : I k) : |det2 (axis i) (axis j)| = K i j := by
  unfold K
  rw [sub_mul, sin_sub]
  simp [det2, axis, unit, cos_add, sin_add]
  rw [← abs_neg (sin _ * cos _ - _)]
  congr 1
  ring

def addWeight (w : I k → ℝ) (j : I k) (a : ℝ) (i : I k) :=
  w i + if i = j then a else 0

lemma form_add (w : I k → ℝ) (j : I k) (a : ℝ) (i : I k) :
    form (addWeight w j a) i = form w i + a * K i j := by
  simp [form, addWeight, add_mul, Finset.sum_add_distrib, ite_mul]

lemma energy_add (w : I k → ℝ) (j : I k) (a : ℝ) :
    energy (addWeight w j a) = energy w + 2*a*form w j := by
  have t : ∑ i, w i * (a * K i j) = a * form w j := by
    unfold form
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Ksym]; ring
  unfold energy
  simp_rw [form_add]
  have h : K j j = 0 := by simp [K]
  simp only [addWeight, add_mul, mul_add, Finset.sum_add_distrib, t, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, h]
  ring

def hull (F : Set P) := convexHull ℝ F
/-- Add points one at a time. The new point is attached to an old one by a
signed segment of length at most C, on one of the k allowed lines. -/
inductive Tree (k : ℕ) : ℕ → Set P → Prop
| start (p : P) : Tree k 0 {p}
| step {m : ℕ} {F : Set P} (prev : Tree k m F) {p : P} (hp : p ∈ F)
    (j : I k) (a : ℝ) (ha : |a| ≤ C k) : Tree k (m+1) (insert (p + vec j a) F)

lemma Tree.finite {m : ℕ} {F : Set P} (t : Tree k m F) : Set.Finite F := by
  induction t with
  | start => exact Set.finite_singleton _
  | step _ _ _ _ _ ih => exact ih.insert _

lemma Tree.ne {m : ℕ} {F : Set P} (t : Tree k m F) : Set.Nonempty F := by
  cases t with
  | start => exact Set.singleton_nonempty _
  | step => exact Set.insert_nonempty _ _

lemma Tree.energy_bound {m F} (t : Tree k m F) :
    ∃ w : I k → ℝ, 0 ≤ ∑ i, w i ∧ (∑ i, w i) ≤ m * C k ∧
      (∀ i x, x ∈ F → ∀ y, y ∈ F → det2 (axis i) x - det2 (axis i) y ≤ form w i) ∧
      volume (hull F) ≤ ENNReal.ofReal (energy w / 4) ∧ 0 ≤ energy w := by
  induction t with
  | start p =>
    refine ⟨fun _ => 0, ?_⟩
    simp [energy, form, hull]
  | @step m F prev p hp j a ha ih =>
    obtain ⟨w, h0, h1, h2, h3, h4⟩ := ih
    have hform : 0 ≤ form w j := by simpa using h2 j p hp p hp
    have ht : ∑ i, addWeight w j |a| i = (∑ i, w i) + |a| := by
      simp [addWeight, Finset.sum_add_distrib]
    refine ⟨addWeight w j |a|, by rw [ht]; positivity, by rw [ht, Nat.cast_succ]; linarith,
      ?_, ?_, by rw [energy_add]; positivity⟩
    · intro i x hx y hy
      rw [form_add]
      have hd : det2 (axis i) (p + vec j a) =
          det2 (axis i) p + a * det2 (axis i) (axis j) := by
        simp [vec, det2]; ring
      rw [← det_axis, ← abs_mul]
      have hnn := abs_nonneg (a * det2 (axis i) (axis j))
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · linarith [h2 i p hp p hp]
      · rw [hd]; linarith [h2 i p hp y hy, le_abs_self (a * det2 (axis i) (axis j))]
      · rw [hd]; linarith [h2 i x hx p hp, neg_le_abs (a * det2 (axis i) (axis j))]
      · linarith [h2 i x hx y hy]
    · rw [energy_add, show (energy w + 2 * |a| * form w j)/4 =
        energy w/4 + |a| * form w j/2 by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
      by_cases hv : vec j a = 0
      · rw [hv, add_zero, Set.insert_eq_of_mem hp]
        exact h3.trans le_self_add
      obtain ⟨q, hq, hmin⟩ := Set.exists_min_image F (det2 (vec j a)) prev.finite prev.ne
      let lo := det2 (vec j a) q
      have hb (x : P) (hx : x ∈ F) : lo ≤ det2 (vec j a) x ∧
          det2 (vec j a) x ≤ lo + |a| * form w j := by
        refine ⟨hmin x hx, ?_⟩
        have he : det2 (vec j a) x - lo = a * (det2 (axis j) x - det2 (axis j) q) := by
          simp [lo, vec, det2]; ring
        have hab : |det2 (axis j) x - det2 (axis j) q| ≤ form w j :=
          abs_le.mpr ⟨by linarith [h2 j q hq x hx], h2 j x hx q hq⟩
        have hh := mul_le_mul_of_nonneg_left hab (abs_nonneg a)
        rw [← abs_mul, ← he] at hh
        linarith [le_abs_self (det2 (vec j a) x - lo)]
      have h := volume_convexHull_insert_le prev.finite hv (subset_convexHull ℝ F hp) hb
      rw [add_sub_cancel_left] at h
      exact h.trans (add_le_add h3 le_rfl)

theorem Tree.area {m F} (t : Tree k m F) (hk : 2 ≤ k) :
    volume (hull F) ≤ ENNReal.ofReal ((m*C k)^2 * cot (θ k/2) / k / 4) := by
  obtain ⟨w,h0,h1,_,h3,_⟩ := t.energy_bound
  apply h3.trans
  apply ENNReal.ofReal_le_ofReal
  gcongr
  exact (energy_le hk w).trans (by have := cotpos hk; gcongr)
end OddHulls
