import OddHulls.Zigzag
/-!
# The leading coefficient for edge-connected regular odd polygons

This is the asymptotic conjecture in Sascha Kurz, arXiv:2612.18485v1, §II.9.
The two finite bounds and the Big-O theorem below require no lower-bound hypothesis.
-/
open Real MeasureTheory Filter Asymptotics
noncomputable section
namespace OddHulls
variable {k n : ℕ}

lemma pick_run (hk : 5 ≤ k) (hn : k+2 ≤ n) :
    ∃ B : ℕ, Odd B ∧ B*k ≤ n-2 ∧ n ≤ B*k+2*k+2 := by
  let q := (n-2)/k
  have hp : 0 < k := by omega
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hp).mpr (by simp; omega)
  let b := (q-1)/2
  have h1 : 2*b+1 ≤ q := by unfold b; omega
  have h2 : q ≤ 2*b+1+1 := by unfold b; omega
  have h3 : q*k ≤ n-2 := Nat.div_mul_le_self _ _
  have h4 : n-2 < (q+1)*k := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self q)
  refine ⟨2*b+1,⟨b,rfl⟩,(Nat.mul_le_mul_right k h1).trans h3,?_⟩
  have h5 := Nat.mul_le_mul_right k h2
  rw [Nat.add_mul,one_mul] at h4 h5
  omega

theorem lower_patch (hk : 5 ≤ k) (ho : Odd k) {B m : ℕ} (hb : Odd B) (hm : B*k ≤ m) :
    alpha k * ((B:ℝ)*k)^2 ≤ M k (m+2) := by
  have hS := legal_patch hk ho (zig_steps hk hb) m
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (upper hk ho hS.2.1)
  have h := ENNReal.toReal_mono hf (zig_area hk ho hb hm)
  have hp := cotpos (by omega : 2 ≤ k)
  have hp' : 0 < (k:ℝ) := by positivity
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  have eq : (B*C k)^2*k*cot (θ k/2)/4 = mainTerm k * ((B:ℝ)*k)^2 := by
    unfold mainTerm; field_simp
  rw [eq] at h
  rw [← normalize hk, div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right h (Apos hk).le).trans ?_
  apply le_csSup (s := {r : ℝ | ∃ S : Set Tile, Legal k (m+2) S ∧ areaRatio k S = r})
  · refine ⟨alpha k * ((↑(m+2:ℕ):ℝ))^2 + 16/A k * (↑(m+2:ℕ):ℝ),?_⟩
    rintro _ ⟨S,hh,rfl⟩
    exact sharp_upper hk ho hh
  · exact ⟨_,hS,rfl⟩

theorem maximum_lower (hk : 5 ≤ k) (ho : Odd k) (hn : 2*k+2 ≤ n) :
    alpha k * ((n:ℝ)-(2*k+2))^2 ≤ M k n := by
  obtain ⟨B,hb,hm,ht⟩ := pick_run hk (show k+2 ≤ n by omega)
  have h := lower_patch hk ho hb hm
  rw [Nat.sub_add_cancel (show 2 ≤ n by omega)] at h
  apply le_trans _ h
  have ha : 0 ≤ alpha k := by rw [← normalize hk]; exact div_nonneg (mainNonneg hk) (Apos hk).le
  have h0 : 2*(k:ℝ)+2 ≤ n := by exact_mod_cast hn
  have h1 : (n:ℝ) ≤ B*k+2*(k:ℝ)+2 := by exact_mod_cast ht
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) ha

/-- Kurz's conjectured asymptotic, for every odd k ≥ 5. -/
theorem asymptotic (hk : 5 ≤ k) (ho : Odd k) :
    (fun n : ℕ => M k n - alpha k * (n:ℝ)^2) =O[atTop] (fun n : ℕ => (n:ℝ)) := by
  apply IsBigO.of_bound (16/A k + 2*(2*(k:ℝ)+2)*alpha k)
  filter_upwards [eventually_ge_atTop (2*k+2)] with n hn
  have ha : 0 ≤ alpha k := by rw [← normalize hk]; exact div_nonneg (mainNonneg hk) (Apos hk).le
  have hp := Apos hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ n by positivity)]
  apply abs_le.mpr
  constructor
  · nlinarith [maximum_lower hk ho hn, show 0 ≤ 16/A k*n by positivity,
      show 0 ≤ alpha k*(2*(k:ℝ)+2)^2 by positivity]
  · nlinarith [maximum_upper hk ho n, show 0 ≤ (2*(k:ℝ)+2)*alpha k*n by positivity]
end OddHulls

#print axioms OddHulls.asymptotic
