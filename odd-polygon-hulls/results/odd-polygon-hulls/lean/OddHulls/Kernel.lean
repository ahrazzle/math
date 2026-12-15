module

public import Mathlib

@[expose] public section

/-! The absolute sine kernel on equally spaced unoriented lines.
Instead of diagonalizing a circulant, we average real-line distance kernels. -/
open Real Finset
noncomputable section
namespace OddHulls
variable {k : ℕ}
abbrev I (k : ℕ) := Fin k
def θ (k : ℕ) : ℝ := π / k
def C (k : ℕ) := cos (θ k / 2)
def K (i j : I k) : ℝ := |sin (((i.val : ℝ) - j.val) * θ k)|
def form (w : I k → ℝ) (i : I k) := ∑ j, w j * K i j
def energy (w : I k → ℝ) := ∑ i, w i * form w i

lemma Ksym (i j : I k) : K i j = K j i := by
  unfold K
  rw [show ((i.val : ℝ) - j.val) * θ k = -(((j.val : ℝ) - i.val) * θ k) by ring,
    sin_neg, abs_neg]

lemma angle (hk : 2 ≤ k) : 0 < θ k ∧ θ k ≤ π / 2 := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨by unfold θ; positivity, div_le_div_of_nonneg_left pi_pos.le (by norm_num) h⟩

lemma period (hk : 2 ≤ k) : k * θ k = π := by
  have h : (k:ℝ) ≠ 0 := by positivity
  unfold θ
  field_simp

lemma cotpos (hk : 2 ≤ k) : 0 < cot (θ k / 2) := by
  obtain ⟨h,g⟩ := angle hk
  rw [cot_eq_cos_div_sin]
  exact div_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos]))

lemma shiftSum (hk : 2 ≤ k) (a : ℕ) :
    (∑ p : I k, |sin (((a : ℝ) + p.val) * θ k)|) = cot (θ k / 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun p => |sin (((a : ℝ) + p) * θ k)|)]
  induction a with
  | zero =>
    obtain ⟨h,g⟩ := angle hk
    have hp := sin_pos_of_pos_of_lt_pi (x := θ k / 2) (by linarith) (by linarith [pi_pos])
    rw [cot_eq_cos_div_sin, eq_div_iff hp.ne', sum_mul]
    let f (p : ℕ) := cos ((p:ℝ) * θ k - θ k / 2) / 2
    calc
      _ = ∑ p ∈ range k, (f p - f (p+1)) := by
        refine sum_congr rfl fun p hpk => ?_
        have p' : (p:ℝ) ≤ k := by exact_mod_cast (mem_range.mp hpk).le
        have hs := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (Nat.cast_nonneg p) h.le)
          ((mul_le_mul_of_nonneg_right p' h.le).trans_eq (period hk))
        simp only [Nat.cast_zero, zero_add, abs_of_nonneg hs, f, Nat.cast_succ]
        rw [show ((p:ℝ)+1)*θ k-θ k/2 = p*θ k+θ k/2 by ring, cos_sub, cos_add]
        ring
      _ = _ := by
        rw [sum_range_sub']
        simp [f, period hk, cos_pi_sub]; ring
  | succ a ih =>
    let f (p : ℕ) := |sin (((a : ℝ) + p) * θ k)|
    have h : f k = f 0 := by
      simp [f, add_mul, period hk, sin_add_pi]
    have t := sum_range_succ f k
    rw [sum_range_succ', h, add_left_inj] at t
    rw [← ih, ← show (∑ p ∈ range k, f p.succ) =
      ∑ p ∈ range k, |sin (((a.succ : ℝ) + p) * θ k)| by
        exact sum_congr rfl fun p _ => by simp [f]; ring_nf]
    exact t

lemma rows (hk : 2 ≤ k) (i : I k) : ∑ j, K i j = cot (θ k/2) := by
  rw [← shiftSum hk (k-i.val)]
  refine sum_congr rfl fun j _ => ?_
  rw [Ksym, K, Nat.cast_sub i.isLt.le,
    show ((k:ℝ) - i.val + j.val) * θ k = (j.val - (i.val:ℝ))*θ k + π by
      linear_combination period hk, sin_add_pi, abs_neg]

private lemma lineAux (w : I k → ℝ) (hw : ∑ i, w i = 0) (s : Finset ℝ) :
    ∀ x : I k → ℝ, (∀ i, x i ∈ s) →
      (∑ i, ∑ j, w i * w j * |x i - x j|) ≤ 0 := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro x hx
    exact sum_nonpos fun i _ => (notMem_empty _ (hx i)).elim
  | insert a s h ih =>
    intro x hx
    by_cases hs : s.Nonempty
    · let b := s.max' hs
      have hb : b ∈ s := max'_mem s hs
      have ha := h b hb
      let y (i : I k) := min (x i) b
      let z (i : I k) : ℝ := if x i = a then 1 else 0
      have aux (i : I k) : x i = a ∨ x i ∈ s := mem_insert.mp (hx i)
      have hys (i : I k) : y i ∈ s := by
        rcases aux i with hi|hi
        · simpa [y, hi, min_eq_right ha.le] using hb
        · have t : x i ≤ b := le_max' s _ hi
          simpa [y, min_eq_left t] using hi
      have hh (i j : I k) : |x i-x j| = |y i-y j| +
          (a-b)*(z i + z j - 2*z i*z j) := by
        unfold y z
        rcases aux i with hi|hi <;> rcases aux j with hj|hj
        · simp [hi, hj]; norm_num
        · have t : x j ≤ b := le_max' s _ hj
          simp [hi, (h _ hj).ne, min_eq_left t, min_eq_right ha.le,
            abs_of_nonneg (sub_nonneg.mpr t), abs_of_nonneg (sub_nonneg.mpr (h _ hj).le)]
        · have t : x i ≤ b := le_max' s _ hi
          simp [hj, (h _ hi).ne, min_eq_left t, min_eq_right ha.le,
            abs_of_nonpos (sub_nonpos.mpr t), abs_of_nonpos (sub_nonpos.mpr (h _ hi).le)]
        · have ti : x i ≤ b := le_max' s _ hi
          have tj : x j ≤ b := le_max' s _ hj
          simp [(h _ hi).ne, (h _ hj).ne, min_eq_left ti, min_eq_left tj]
      let u (i : I k) := w i * z i
      have ht (i j : I k) : w i*w j*|x i-x j| = w i*w j*|y i-y j| +
          (a-b)*(u i*w j + w i*u j - 2*u i*u j) := by rw [hh]; unfold u; ring
      simp only [ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hw, mul_zero, zero_add, zero_mul, zero_sub]
      nlinarith [ih y hys, mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg (∑ i, u i))]
    · have ha (i) : x i = a := by simpa [not_nonempty_iff_eq_empty.mp hs] using hx i
      simp [ha]


lemma conditional (hk : 2 ≤ k) (w : I k → ℝ) (hw : ∑ i, w i = 0) :
    energy w ≤ 0 := by
  let x (p i : I k) := cos ((2*i.val + (p.val:ℝ))*θ k)
  have hx (i j : I k) : (∑ p, |x p i - x p j|) = 2*cot (θ k/2)*K i j := by
    calc
      _ = ∑ p : I k, 2*|sin (((↑(i.val+j.val) : ℝ)+p.val)*θ k)| * K i j := by
        refine sum_congr rfl fun p _ => ?_
        unfold x K
        rw [cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (show (0:ℝ)<2 by norm_num),
          Nat.cast_add]
        congr 4 <;> ring
      _ = _ := by rw [← sum_mul, ← mul_sum, shiftSum hk]
  have H (p : I k) := lineAux w hw (univ.image (x p)) (x p) (fun i => mem_image_of_mem _ (mem_univ i))
  apply nonpos_of_mul_nonpos_right _ (mul_pos (by norm_num : (0:ℝ)<2) (cotpos hk))
  calc
    _ = ∑ i, ∑ j, ∑ p, w i*w j*|x p i-x p j| := by
      simp only [← mul_sum, hx, energy, form]
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ p, ∑ i, ∑ j, w i*w j*|x p i-x p j| := by
      rw [sum_comm (f := fun i p => ∑ j, w i*w j*|x p i-x p j|) (s := univ) (t := univ) |>.symm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ 0 := sum_nonpos fun p _ => H p

lemma form_sum (hk : 2 ≤ k) (w : I k → ℝ) :
    ∑ i, form w i = (∑ j, w j) * cot (θ k / 2) := by
  unfold form
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  conv_lhs => arg 2; arg 2; ext i; rw [Ksym]
  rw [rows hk]

theorem energy_le (hk : 2 ≤ k) (w : I k → ℝ) :
    energy w ≤ (∑ j, w j)^2 * cot (θ k/2) / k := by
  have kp : (0:ℝ) < k := by positivity
  let a := (∑ j, w j) / (k:ℝ)
  have ha : (k:ℝ) * a = ∑ j, w j := by unfold a; field_simp
  have h := conditional hk (fun i => w i - a) (by
    simp [sum_sub_distrib, I, ha])
  have hh (i : I k) : form (fun j => w j-a) i = form w i - a*cot (θ k/2) := by
    unfold form
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, rows hk]
  unfold energy at *
  simp only [hh, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, form_sum hk,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, I] at h
  unfold a at h
  field_simp at h ⊢
  nlinarith
end OddHulls
