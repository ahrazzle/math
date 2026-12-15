import OddHulls.Cells
open Real MeasureTheory
noncomputable section
namespace OddHulls
variable {k n : ℕ}

/-- Area unit for a regular k-gon of apothem 1/2. -/
def A (k : ℕ) : ℝ := k * tan (θ k) / 4
def alpha (k : ℕ) : ℝ :=
  cos (π / (2*k)) ^ 2 * cot (π/k) * cot (π/(2*k)) / (k:ℝ)^2

lemma Apos (hk : 5 ≤ k) : 0 < A k := by
  have h0 := (angle (by omega : 2 ≤ k)).1
  have h1 : θ k < π/2 := div_lt_div_of_pos_left pi_pos (by norm_num)
    (by exact_mod_cast (show 2 < k by omega))
  have := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  unfold A
  positivity

lemma normalize (_hk : 5 ≤ k) : mainTerm k / A k = alpha k := by
  have h : θ k/2 = π/(2*k) := by unfold θ; ring
  have hh : cot (π/k) = (tan (θ k))⁻¹ := by rw [θ,cot_eq_cos_div_sin,tan_eq_sin_div_cos,inv_div]
  unfold mainTerm C A alpha
  rw [h,hh]
  ring

lemma mainNonneg (hk : 5 ≤ k) : 0 ≤ mainTerm k := by
  have := cotpos (by omega : 2 ≤ k)
  unfold mainTerm
  positivity

def areaRatio (k : ℕ) (S : Set Tile) :=
  (volume (hull (region k S))).toReal / A k

/-- Starting with a pair and making n - 2 attachments lists exactly n tiles.
Nonoverlap uses interiors in the ambient plane. -/
def Legal (k n : ℕ) (S : Set Tile) : Prop :=
  2 ≤ n ∧ Assembly k (n-2) S ∧ S.ncard = n ∧
  S.Pairwise (fun u v => Disjoint (interior (u.cell k)) (interior (v.cell k)))

def M (k n : ℕ) : ℝ := sSup {r : ℝ | ∃ S : Set Tile, Legal k n S ∧ areaRatio k S = r}

theorem sharp_upper {S : Set Tile} (hk : 5 ≤ k) (ho : Odd k) (a : Legal k n S) :
    areaRatio k S ≤ alpha k * (n:ℝ)^2 + 16 / A k * n := by
  have h := upper hk ho a.2.1
  have hm := mainNonneg hk
  have hp := Apos hk
  have t := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_ofReal (by positivity), Nat.cast_sub a.1, Nat.cast_ofNat] at t
  have h2 : 2 ≤ (n:ℝ) := by exact_mod_cast a.1
  unfold areaRatio
  rw [← normalize hk, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  exact t.trans (by nlinarith [mul_nonneg hm (show 0 ≤ (n:ℝ)-1 by linarith)])

theorem maximum_upper (hk : 5 ≤ k) (ho : Odd k) (n : ℕ) :
    M k n ≤ alpha k * (n:ℝ)^2 + 16 / A k * n := by
  unfold M
  by_cases h : {r : ℝ | ∃ S : Set Tile, Legal k n S ∧ areaRatio k S = r}.Nonempty
  · apply csSup_le h
    rintro r ⟨S,hS,rfl⟩
    exact sharp_upper hk ho hS
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty, ← normalize hk]
    have := mainNonneg hk
    have := Apos hk
    positivity

end OddHulls
