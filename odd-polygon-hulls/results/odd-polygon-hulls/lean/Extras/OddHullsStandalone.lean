import Mathlib

/-!
# Maximum hull area for odd regular polygons

Lean 4.36.0, Mathlib v4.36.0. See OddHulls.asymptotic and checked_statement at the end.
Source problem: Sascha Kurz, arXiv:2612.18485v1, §II.9.
The model fixes the apothem at 1/2, builds an assembly by full-side attachments,
and measures its convex hull by planar Lebesgue measure in units of k tan(π/k)/4.

The slicing and transport arguments, determinant definition and parallelogram lemmas
are adapted from Pragyaan Gaur's Polyhex-Hull (d3fa0287ad18bf435e3b16b779e16cedeca21476).
-/
/-
MIT License

Copyright (c) 2026 Pragyaan Gaur

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

set_option autoImplicit false

/- OddHulls/Slicing.lean -/
section
/-!
# Area growth by slicing

The two geometric inequalities of the proof are both of the form "a convex set grows by at most
so much area when it is stretched in one direction". We prove them by slicing along horizontal
lines (Fubini) in coordinates where the stretching direction is `(1, 0)`, and then transport them
to an arbitrary direction `v` by a linear map of determinant one.

* `volume_add_segment_le`: `area(K + [0, v]) ≤ area K + width_{det(v,·)} K`.
* `volume_convexHull_insert_le`: for `x ∈ K`,
  `area(conv(K ∪ {x + v})) ≤ area K + ½ width_{det(v,·)} K`.
-/

namespace Polyhex

open MeasureTheory Set
open scoped Pointwise

/-- Horizontal sections of a convex set are intervals. -/
lemma section_ordConnected {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (y : ℝ) :
    ((fun x : ℝ => (x, y)) ⁻¹' K).OrdConnected := by
  have hc : Convex ℝ ((fun x : ℝ => (x, y)) ⁻¹' K) := by
    intro a ha b hb θ φ hθ hφ hθφ
    simp only [mem_preimage] at ha hb ⊢
    have := hK ha hb hθ hφ hθφ
    convert this using 1
    ext
    · simp [smul_eq_mul]
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      rw [← add_mul, hθφ, one_mul]
  exact hc.ordConnected

/-- The slicing lemma: if every point of `E` lies to the right of a point of the convex set `K` on
the same horizontal line, at distance at most `h y`, then `E` has at most `∫ h` more area. -/
theorem volume_le_of_slices {K E : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsClosed K)
    (hE : MeasurableSet E) (h : ℝ → ℝ)
    (hyp : ∀ p ∈ E, ∃ q ∈ K, q.2 = p.2 ∧ q.1 ≤ p.1 ∧ p.1 ≤ q.1 + h p.2) :
    volume E ≤ volume K + ∫⁻ y, ENNReal.ofReal (h y) := by
  have hmeas : MeasurableSet (E \ K) := hE.diff hKc.measurableSet
  calc volume E ≤ volume (E ∩ K) + volume (E \ K) := by
        conv_lhs => rw [← inter_union_sdiff E K]
        exact measure_union_le _ _
    _ ≤ volume K + volume (E \ K) := by gcongr; exact inter_subset_right
    _ ≤ volume K + ∫⁻ y, ENNReal.ofReal (h y) := by
        gcongr
        rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
        refine lintegral_mono fun y => ?_
        set T := (fun x : ℝ => (x, y)) ⁻¹' (E \ K) with hT
        -- every point of the section lies strictly to the right of the section of `K`
        have right : ∀ x ∈ T, ∃ x₀, (x₀, y) ∈ K ∧ x ≤ x₀ + h y ∧
            ∀ k, (k, y) ∈ K → k < x := by
          intro x hx
          simp only [hT, mem_preimage, mem_sdiff] at hx
          obtain ⟨q, hq, hq2, hq1, hqh⟩ := hyp _ hx.1
          simp only at hq2 hq1 hqh
          have hqK : (q.1, y) ∈ K := by rw [← hq2]; exact hq
          refine ⟨q.1, hqK, hqh, fun k hk => ?_⟩
          by_contra hkx
          push Not at hkx
          have := (section_ordConnected hK y).out hqK hk ⟨hq1, hkx⟩
          exact hx.2 this
        have key : ∀ x ∈ T, ∀ x' ∈ T, x' - x ≤ h y := by
          intro x hx x' hx'
          obtain ⟨x₀, -, -, hlt⟩ := right x hx
          obtain ⟨x₀', hK', hle', -⟩ := right x' hx'
          have := hlt x₀' hK'
          linarith
        calc volume T ≤ Metric.ediam T := Real.volume_le_diam T
          _ ≤ ENNReal.ofReal (h y) := by
            apply Metric.ediam_le
            intro x hx x' hx'
            rw [edist_dist, Real.dist_eq]
            apply ENNReal.ofReal_le_ofReal
            rw [abs_le]
            constructor <;> linarith [key x hx x' hx', key x' hx' x hx]

/-! ### Stretching along the horizontal axis -/

lemma mem_segment_zero_e1 {u : ℝ × ℝ} (hu : u ∈ segment ℝ 0 ((1 : ℝ), (0 : ℝ))) :
    0 ≤ u.1 ∧ u.1 ≤ 1 ∧ u.2 = 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
  simp only [smul_zero, zero_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
  exact ⟨hb, by linarith, trivial⟩

theorem volume_add_segment_e1_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsClosed K)
    (hE : MeasurableSet (K + segment ℝ 0 ((1 : ℝ), (0 : ℝ)))) {lo hi : ℝ}
    (hb : ∀ k ∈ K, lo ≤ k.2 ∧ k.2 ≤ hi) :
    volume (K + segment ℝ 0 ((1 : ℝ), (0 : ℝ))) ≤ volume K + ENNReal.ofReal (hi - lo) := by
  classical
  let h : ℝ → ℝ := fun y => if y ∈ Icc lo hi then 1 else 0
  refine (volume_le_of_slices hK hKc hE h ?_).trans ?_
  · rintro p ⟨k, hk, u, hu, rfl⟩
    obtain ⟨hu0, hu1, hu2⟩ := mem_segment_zero_e1 hu
    refine ⟨k, hk, by simp [hu2], by simp; linarith, ?_⟩
    have : (k + u).2 ∈ Icc lo hi := by simp [hu2]; exact hb k hk
    simp only [h, this, ite_true]
    simp; linarith
  · gcongr
    have : (fun y => ENNReal.ofReal (h y)) = (Icc lo hi).indicator 1 := by
      funext y
      by_cases hy : y ∈ Icc lo hi
      · simp only [h, ite_eq_left hy, ENNReal.ofReal_one, Set.indicator_of_mem hy, Pi.one_apply]
      · simp only [h, ite_eq_right hy, ENNReal.ofReal_zero, Set.indicator_of_notMem hy]
    rw [this, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]

/-- The tent function used for point insertion. -/
noncomputable def tent (lo hi : ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y ∧ y ≤ hi then 1 - y / hi else if lo ≤ y ∧ y < 0 then 1 - y / lo else 0

lemma lintegral_tent_le {lo hi : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    ∫⁻ y, ENNReal.ofReal (tent lo hi y) ≤ ENNReal.ofReal ((hi - lo) / 2) := by
  classical
  have hsplit : (fun y => ENNReal.ofReal (tent lo hi y))
      = fun y => (Icc 0 hi).indicator (fun y => ENNReal.ofReal (1 - y / hi)) y
        + (Ico lo 0).indicator (fun y => ENNReal.ofReal (1 - y / lo)) y := by
    funext y
    simp only [tent, indicator, mem_Icc, mem_Ico]
    by_cases h1 : 0 ≤ y ∧ y ≤ hi
    · have h2 : ¬ (lo ≤ y ∧ y < 0) := fun h => by linarith [h.2, h1.1]
      simp [h1, h2]
    · by_cases h2 : lo ≤ y ∧ y < 0 <;> simp [h1, h2]
  rw [hsplit, lintegral_add_left' ((Measurable.ennreal_ofReal (by fun_prop)).indicator
      measurableSet_Icc).aemeasurable,
    lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Ico]
  have I1 : ∫⁻ y in Icc 0 hi, ENNReal.ofReal (1 - y / hi) = ENNReal.ofReal (hi / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hhi]
      rcases hhi.eq_or_lt with h0 | h0
      · subst h0; simp
      · simp only [intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_id.div_const _), intervalIntegral.integral_const,
          intervalIntegral.integral_div, integral_id]
        field_simp
        ring
    · exact (by fun_prop : Continuous fun y : ℝ => 1 - y / hi).integrableOn_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rcases hhi.eq_or_lt with h0 | h0
      · subst h0; simp
      · have : y / hi ≤ 1 := (div_le_one h0).mpr hy.2
        simp only [Pi.zero_apply]; linarith
  have I2 : ∫⁻ y in Ico lo 0, ENNReal.ofReal (1 - y / lo) = ENNReal.ofReal (-lo / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hlo]
      rcases hlo.eq_or_lt with h0 | h0
      · subst h0; simp
      · simp only [intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegral.intervalIntegrable_id.div_const _), intervalIntegral.integral_const,
          intervalIntegral.integral_div, integral_id]
        have hne : lo ≠ 0 := h0.ne
        field_simp
        ring
    · exact ((by fun_prop : Continuous fun y : ℝ => 1 - y / lo).integrableOn_Icc).mono_set
        Ico_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
      rcases hlo.eq_or_lt with h0 | h0
      · subst h0; simp at hy
      · have : y / lo ≤ 1 := by
          rw [div_le_one_of_neg h0]; exact hy.1
        simp only [Pi.zero_apply]; linarith
  rw [I1, I2, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  apply le_of_eq
  congr 1
  ring

theorem volume_convexHull_insert_e1_le {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsClosed K)
    (h0 : (0 : ℝ × ℝ) ∈ K) (hE : MeasurableSet (convexHull ℝ (insert ((1 : ℝ), (0 : ℝ)) K)))
    {lo hi : ℝ} (hb : ∀ k ∈ K, lo ≤ k.2 ∧ k.2 ≤ hi) :
    volume (convexHull ℝ (insert ((1 : ℝ), (0 : ℝ)) K))
      ≤ volume K + ENNReal.ofReal ((hi - lo) / 2) := by
  have hlo : lo ≤ 0 := by simpa using (hb 0 h0).1
  have hhi : 0 ≤ hi := by simpa using (hb 0 h0).2
  refine (volume_le_of_slices hK hKc hE (tent lo hi) ?_).trans ?_
  · intro p hp
    rw [convexHull_insert ⟨0, h0⟩, hK.convexHull_eq, mem_convexJoin] at hp
    obtain ⟨v, hv, k, hk, a, b, ha, hb', hab, rfl⟩ := hp
    simp only [mem_singleton_iff] at hv
    subst hv
    -- the point is `b • k` shifted right by `a`
    have hbk : b • k ∈ K := hK.smul_mem_of_zero_mem h0 hk ⟨hb', by linarith⟩
    have hy : (a • ((1 : ℝ), (0 : ℝ)) + b • k).2 = b * k.2 := by simp
    have hx : (a • ((1 : ℝ), (0 : ℝ)) + b • k).1 = b * k.1 + a := by simp; ring
    refine ⟨b • k, hbk, by rw [hy]; simp, by rw [hx]; simp [ha], ?_⟩
    obtain ⟨hlk, hkh⟩ := hb k hk
    rw [hx, hy, Prod.smul_fst, smul_eq_mul, add_le_add_iff_left]
    have ha' : a = 1 - b := by linarith
    unfold tent
    by_cases hpos : 0 ≤ b * k.2
    · have hle : b * k.2 ≤ b * hi := mul_le_mul_of_nonneg_left hkh hb'
      have hle' : b * k.2 ≤ hi := by nlinarith
      rw [ite_eq_left ⟨hpos, hle'⟩]
      rcases hhi.eq_or_lt with h0' | h0'
      · subst h0'; simp only [div_zero, sub_zero]; linarith
      · have : b * k.2 / hi ≤ b := by rw [div_le_iff₀ h0']; linarith
        linarith
    · push Not at hpos
      have hge : b * lo ≤ b * k.2 := mul_le_mul_of_nonneg_left hlk hb'
      have hge' : lo ≤ b * k.2 := by nlinarith
      rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_left ⟨hge', hpos⟩]
      rcases hlo.eq_or_lt with h0' | h0'
      · subst h0'; linarith
      · have : b * k.2 / lo ≤ b := by rw [div_le_iff_of_neg h0']; linarith
        linarith
  · gcongr
    exact lintegral_tent_le hlo hhi

end Polyhex
end

/- OddHulls/Transport.lean -/
section
/-!
# Arbitrary directions

For `v ≠ 0` the linear map `align v : p ↦ (⟪v, p⟫ / |v|², det(v, p))` has determinant one, sends
`v` to `(1, 0)`, and turns the functional `det(v, ·)` into the second coordinate. This transports
the horizontal inequalities of `PolyhexHull.Slicing` to every direction.

All convex sets here are convex hulls of finite sets, which keeps compactness trivial.
-/

namespace Polyhex

open MeasureTheory Set
open scoped Pointwise

variable {v : ℝ × ℝ}
noncomputable def det2 (v p : ℝ × ℝ) : ℝ := v.1 * p.2 - v.2 * p.1

/-- A determinant-one linear map sending `v` to `(1, 0)`. -/
noncomputable def align (v : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := ((v.1 * p.1 + v.2 * p.2) / (v.1 ^ 2 + v.2 ^ 2), v.1 * p.2 - v.2 * p.1)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

lemma norm_sq_pos (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  rcases v with ⟨a, b⟩
  have : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; exact hv (by simp [h.1, h.2])
  rcases this with h | h
  · have := sq_pos_of_ne_zero h; positivity
  · have := sq_pos_of_ne_zero h; positivity

lemma align_self (hv : v ≠ 0) : align v v = ((1 : ℝ), (0 : ℝ)) := by
  have := norm_sq_pos hv
  ext
  · simp only [align, LinearMap.coe_mk, AddHom.coe_mk]; field_simp
  · simp only [align, LinearMap.coe_mk, AddHom.coe_mk]; ring

@[simp] lemma align_snd (p : ℝ × ℝ) : (align v p).2 = det2 v p := by
  simp [align, det2]

lemma align_det (hv : v ≠ 0) : LinearMap.det (align v) = 1 := by
  have hpos := norm_sq_pos hv
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, align, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp
  ring

lemma volume_image_align (hv : v ≠ 0) (s : Set (ℝ × ℝ)) : volume (align v '' s) = volume s := by
  rw [Measure.addHaar_image_linearMap, align_det hv]
  simp

lemma volume_image_affine (hv : v ≠ 0) (x : ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    volume ((fun p => align v (p - x)) '' s) = volume s := by
  have : (fun p => align v (p - x)) '' s = align v '' ((fun p => p - x) '' s) := by
    rw [image_image]
  rw [this, volume_image_align hv]
  simp only [sub_eq_add_neg, image_add_right, neg_neg]
  exact measure_preimage_add_right _ _ _

lemma isCompact_convexHull_finite {F : Set (ℝ × ℝ)} (hF : F.Finite) :
    IsCompact (convexHull ℝ F) := hF.isCompact_convexHull ℝ

/-- Bounds on a linear functional pass to convex hulls. -/
lemma det_bounds_convexHull {F : Set (ℝ × ℝ)} {lo hi : ℝ}
    (hb : ∀ p ∈ F, lo ≤ det2 v p ∧ det2 v p ≤ hi) :
    ∀ p ∈ convexHull ℝ F, lo ≤ det2 v p ∧ det2 v p ≤ hi := by
  have hconv : Convex ℝ {p : ℝ × ℝ | lo ≤ det2 v p ∧ det2 v p ≤ hi} := by
    have : {p : ℝ × ℝ | lo ≤ det2 v p ∧ det2 v p ≤ hi}
        = {p | lo ≤ (align v p).2} ∩ {p | (align v p).2 ≤ hi} := by
      ext p; simp
    rw [this]
    exact (convex_halfSpace_ge ((LinearMap.snd ℝ ℝ ℝ).comp (align v)).isLinear lo).inter
      (convex_halfSpace_le ((LinearMap.snd ℝ ℝ ℝ).comp (align v)).isLinear hi)
  exact fun p hp => convexHull_min (t := {p : ℝ × ℝ | lo ≤ det2 v p ∧ det2 v p ≤ hi}) hb hconv hp

/-- `area(conv F + [0, v]) ≤ area(conv F) + (hi - lo)` when `det(v, ·) ∈ [lo, hi]` on `F`. -/
theorem volume_add_segment_le {F : Set (ℝ × ℝ)} (hF : F.Finite) (hv : v ≠ 0) {lo hi : ℝ}
    (hb : ∀ p ∈ F, lo ≤ det2 v p ∧ det2 v p ≤ hi) :
    volume (convexHull ℝ F + segment ℝ 0 v) ≤ volume (convexHull ℝ F) + ENNReal.ofReal (hi - lo) := by
  set K := convexHull ℝ F
  have hKc : IsCompact K := hF.isCompact_convexHull ℝ
  have hseg : IsCompact (segment ℝ (0 : ℝ × ℝ) v) := by
    rw [← convexHull_pair]; exact (toFinite _).isCompact_convexHull ℝ
  have himg : align v '' (K + segment ℝ 0 v) = align v '' K + segment ℝ 0 ((1 : ℝ), (0 : ℝ)) := by
    rw [image_add, ← align_self hv]
    congr 1
    have := image_segment ℝ (align v).toAffineMap 0 v
    simpa using this
  have hcont : Continuous (align v) := LinearMap.continuous_of_finiteDimensional _
  rw [← volume_image_align hv, himg, ← volume_image_align hv K]
  apply volume_add_segment_e1_le
  · exact (convex_convexHull ℝ F).linear_image (align v)
  · exact (hKc.image hcont).isClosed
  · rw [← himg]; exact ((hKc.add hseg).image hcont).isClosed.measurableSet
  · rintro _ ⟨k, hk, rfl⟩
    simpa using det_bounds_convexHull hb k hk

/-- `area(conv (F ∪ {x + v})) ≤ area(conv F) + (hi - lo)/2` for `x ∈ conv F`. -/
theorem volume_convexHull_insert_le {F : Set (ℝ × ℝ)} (hF : F.Finite) (hv : v ≠ 0) {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ F) {lo hi : ℝ} (hb : ∀ p ∈ F, lo ≤ det2 v p ∧ det2 v p ≤ hi) :
    volume (convexHull ℝ (insert (x + v) F))
      ≤ volume (convexHull ℝ F) + ENNReal.ofReal ((hi - lo) / 2) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun p => align v (p - x) with hT
  set TA : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    (align v).toAffineMap.comp (AffineMap.id ℝ (ℝ × ℝ) - AffineMap.const ℝ (ℝ × ℝ) x)
  have hTA : ⇑TA = T := by
    funext p; simp [TA, hT]
  have hcont : Continuous T := by
    rw [hT]; exact (LinearMap.continuous_of_finiteDimensional _).comp (continuous_sub_right x)
  have hdet : ∀ p, (T p).2 = det2 v p - det2 v x := by
    intro p; simp [hT, det2]
  have hK : T '' convexHull ℝ F = convexHull ℝ (T '' F) := by
    rw [← hTA, AffineMap.image_convexHull]
  have hE : T '' convexHull ℝ (insert (x + v) F)
      = convexHull ℝ (insert ((1 : ℝ), (0 : ℝ)) (convexHull ℝ (T '' F))) := by
    rw [← hTA, AffineMap.image_convexHull, image_insert_eq, hTA]
    have h1 : T (x + v) = ((1 : ℝ), (0 : ℝ)) := by simp [hT, align_self hv]
    rw [h1]
    apply Subset.antisymm
    · exact convexHull_mono (insert_subset_insert (subset_convexHull ℝ _))
    · refine convexHull_min (insert_subset_iff.mpr ⟨subset_convexHull ℝ _ (mem_insert _ _), ?_⟩)
        (convex_convexHull ℝ _)
      exact convexHull_mono (subset_insert _ _)
  have hfin : (T '' F).Finite := hF.image T
  rw [← volume_image_affine hv x, ← volume_image_affine hv x (convexHull ℝ F)]
  change volume (T '' _) ≤ volume (T '' _) + _
  rw [hE, hK]
  have h0 : (0 : ℝ × ℝ) ∈ convexHull ℝ (T '' F) := by
    rw [← hK]; exact ⟨x, hx, by simp [hT]⟩
  have hb' : ∀ k ∈ convexHull ℝ (T '' F), lo - det2 v x ≤ k.2 ∧ k.2 ≤ hi - det2 v x := by
    intro k hk
    rw [← hK] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    rw [hdet]
    have := det_bounds_convexHull hb p hp
    constructor <;> linarith [this.1, this.2]
  have := volume_convexHull_insert_e1_le (convex_convexHull ℝ _)
    ((hfin.isCompact_convexHull ℝ).isClosed) h0 ?_ hb'
  · convert this using 3
    ring
  · have hfin' : (insert ((1 : ℝ), (0 : ℝ)) (T '' F)).Finite := hfin.insert _
    have : convexHull ℝ (insert ((1 : ℝ), (0 : ℝ)) (convexHull ℝ (T '' F)))
        = convexHull ℝ (insert ((1 : ℝ), (0 : ℝ)) (T '' F)) := by
      apply Subset.antisymm
      · refine convexHull_min (insert_subset_iff.mpr ⟨subset_convexHull ℝ _ (mem_insert _ _), ?_⟩)
          (convex_convexHull ℝ _)
        exact convexHull_mono (subset_insert _ _)
      · exact convexHull_mono (insert_subset_insert (subset_convexHull ℝ _))
    rw [this]
    exact (hfin'.isCompact_convexHull ℝ).isClosed.measurableSet

end Polyhex
end

/- OddHulls/Kernel.lean -/
section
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
end
end

/- OddHulls/Tree.lean -/
section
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
end
end

/- OddHulls/Pad.lean -/
section
open Real MeasureTheory Polyhex
open scoped Pointwise
noncomputable section
namespace OddHulls
variable {k m : ℕ} {F : Set P}

lemma Tree.radius (t : Tree k m F) : ∃ p : P, ∀ x ∈ F,
    |x.1-p.1| ≤ m ∧ |x.2-p.2| ≤ m := by
  induction t with
  | start p => exact ⟨p, by simp⟩
  | @step m F prev x hx j a ha ih =>
    obtain ⟨p,hp⟩ := ih
    have h := hp x hx
    have h1 := ha.trans (cos_le_one _)
    have h2 : |(vec j a).1| ≤ 1 := by
      simp only [vec, axis, unit, Prod.smul_fst, smul_eq_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (abs_cos_le_one _)
    have h3 : |(vec j a).2| ≤ 1 := by
      simp only [vec, axis, unit, Prod.smul_snd, smul_eq_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (abs_sin_le_one _)
    refine ⟨p, fun y hy => ?_⟩
    rw [Nat.cast_succ]
    rcases hy with rfl | hy
    · rw [Prod.fst_add, Prod.snd_add, add_sub_right_comm, add_sub_right_comm x.2]
      exact ⟨(abs_add_le _ _).trans (add_le_add h.1 h2), (abs_add_le _ _).trans (add_le_add h.2 h3)⟩
    · exact ⟨(hp y hy).1.trans (by linarith), (hp y hy).2.trans (by linarith)⟩

def east : P := (4,0)
def north : P := (0,4)
def thicker (F : Set P) := F + {0,east} + {0,north}

theorem Tree.thick (t : Tree k m F) :
    volume (hull (thicker F)) ≤ volume (hull F) + ENNReal.ofReal (16*m+16) := by
  obtain ⟨p,hp⟩ := t.radius
  have h1 : volume (hull (F + {0,east})) ≤ volume (hull F) + ENNReal.ofReal (8*m) := by
    unfold hull
    rw [convexHull_add, convexHull_pair, show 8*(m:ℝ) = 4*(p.2+m)-4*(p.2-m) by ring]
    apply volume_add_segment_le t.finite (show east ≠ 0 by simp [east])
    intro x hx
    have h := abs_le.mp (hp x hx).2
    simp [det2,east]; constructor <;> linarith
  have h2 : volume (hull (thicker F)) ≤ volume (hull (F + {0,east})) +
      ENNReal.ofReal (8*m+16) := by
    unfold thicker hull
    rw [convexHull_add, convexHull_pair,
      show 8*(m:ℝ)+16 = (-4)*(p.1-m)-(-4)*(p.1+m+4) by ring]
    apply volume_add_segment_le (t.finite.add (Set.toFinite _)) (show north ≠ 0 by simp [north])
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have h := abs_le.mp (hp x hx).1
    rcases hy with rfl|rfl <;> simp [north, east, det2] <;> constructor <;> linarith
  rw [show 16*(m:ℝ)+16 = 8*m+(8*m+16) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc]
  exact h2.trans (add_le_add h1 le_rfl)

def Close (x p : P) := |x.1-p.1| ≤ 2 ∧ |x.2-p.2| ≤ 2

lemma box {x p : P} (hp : p ∈ F) (hx : Close x p) :
    x + ((2,2) : P) ∈ hull (thicker F) := by
  have h1 := abs_le.mp hx.1
  have h2 := abs_le.mp hx.2
  let a := (x.1+2-p.1)/4
  let b := (x.2+2-p.2)/4
  unfold hull thicker
  rw [convexHull_add, convexHull_add, convexHull_pair, convexHull_pair,
      segment_eq_image, segment_eq_image]
  refine ⟨_, ⟨p, subset_convexHull ℝ F hp, _, ⟨a, ?_, rfl⟩, rfl⟩, _, ⟨b, ?_, rfl⟩, ?_⟩
  · constructor <;> unfold a <;> linarith
  · constructor <;> unfold b <;> linarith
  · ext <;> simp [east, north, a, b]

def mainTerm (k : ℕ) : ℝ := C k ^ 2 * cot (θ k / 2) / k / 4

theorem Tree.cover (t : Tree k m F) (hk : 2 ≤ k) (S : Set P)
    (hc : ∀ x ∈ S, ∃ p ∈ F, Close x p) :
    volume (hull S) ≤ ENNReal.ofReal (mainTerm k * m^2 + 16*m + 16) := by
  have sub : hull S ⊆ (fun x : P => x + (2,2)) ⁻¹' hull (thicker F) := by
    apply convexHull_min
    · intro x hx
      obtain ⟨p,hp,hh⟩ := hc x hx
      exact box hp hh
    · exact (convex_convexHull ℝ (thicker F)).affine_preimage
        (AffineMap.id ℝ P + AffineMap.const ℝ P ((2,2) : P))
  have h := measure_mono (μ := volume) sub
  rw [measure_preimage_add_right] at h
  have hm : 0 ≤ mainTerm k := by unfold mainTerm; have := cotpos hk; positivity
  rw [add_assoc, ENNReal.ofReal_add (by positivity) (by positivity)]
  apply h.trans
  apply t.thick.trans
  have q := t.area hk
  rw [show (m*C k)^2 * cot (θ k/2) / k / 4 = mainTerm k * m^2 by unfold mainTerm; ring] at q
  exact add_le_add q le_rfl

end OddHulls
end
end

/- OddHulls/Cells.lean -/
section
open Real MeasureTheory
noncomputable section
namespace OddHulls
variable {k m : ℕ}

lemma chord_length (hk : 2 ≤ k) (ho : Odd k) (r : I k) :
    |sin (r.val * θ k)| ≤ C k := by
  have hθ := (angle hk).1
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) r.val) hθ.le
  have hπ : (r.val:ℝ) * θ k ≤ π :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast r.isLt.le : (r.val:ℝ) ≤ k) hθ.le).trans_eq
      (period hk)
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 hπ), C, ← sin_pi_div_two_sub]
  obtain ⟨l,hl⟩ := ho
  by_cases h : 2*r.val+1 ≤ k
  · have ht : (2*(r.val:ℝ)+1)*θ k ≤ π :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h : 2*(r.val:ℝ)+1 ≤ k) hθ.le).trans_eq
        (period hk)
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_pos]
  · have hh : k+1 ≤ 2*r.val := by omega
    have ht := mul_le_mul_of_nonneg_right
      (show (k:ℝ)+1 ≤ 2*r.val by exact_mod_cast hh) hθ.le
    rw [← sin_pi_sub (r.val*θ k)]
    apply sin_le_sin_of_le_of_le_pi_div_two <;> linarith [pi_pos, period hk]

/-- An anchor is the midpoint of a distinguished side. The outward normal there
has angle tπ/k. The first tile can have t = 0 by a rigid motion. -/
structure Tile where
  anchor : P
  t : ℕ

def radius (k : ℕ) := 1 / (2 * cos (θ k))
def Tile.center (u : Tile) (k : ℕ) := u.anchor - (1/2:ℝ) • unit (u.t*θ k)
def Tile.vertex (u : Tile) (r : I k) : P :=
  u.center k + radius k • unit ((u.t+2*(r.val:ℝ)+1)*θ k)
def Tile.cell (u : Tile) (k : ℕ) := hull (Set.range (u.vertex (k := k)))
def Tile.side (u : Tile) (r : I k) : P :=
  u.center k + (1/2:ℝ) • unit ((u.t+2*(r.val:ℝ))*θ k)
/-- Place a new tile across the side r, reversing the outward normal. -/
def Tile.across (u : Tile) (r : I k) : Tile := ⟨u.side r, u.t+2*r.val+k⟩
def Tile.opposite (u : Tile) (k : ℕ) : Tile := ⟨u.anchor, u.t+k⟩

lemma turn (hk : 2 ≤ k) (n : ℕ) :
    ∃ j : I k, ∃ s : ℝ, |s| = 1 ∧ unit (n*θ k + π/2) = s • axis j := by
  let j : I k := ⟨n%k, Nat.mod_lt n (by omega)⟩
  have t : (n:ℝ) = (j.val:ℝ) + (n/k:ℕ)*(k:ℝ) := by
    exact_mod_cast (show n = j.val + n/k*k by dsimp [j]; rw [Nat.mul_comm, Nat.mod_add_div])
  refine ⟨j, cos ((n/k:ℕ)*π), ?_, ?_⟩
  · simpa only [Int.cast_natCast] using abs_cos_int_mul_pi (n/k:ℕ)
  · have eq : n*θ k + π/2 = j.val*θ k + π/2 + (n/k:ℕ)*π := by
      linear_combination θ k * t + ((n/k:ℕ):ℝ) * period hk
    rw [eq]
    ext <;> simp [unit,axis,cos_add,sin_add,sin_nat_mul_pi] <;> ring

lemma chord (hk : 2 ≤ k) (ho : Odd k) (u : Tile) (r : I k) :
    ∃ j : I k, ∃ a : ℝ, |a| ≤ C k ∧ u.side r = u.anchor + vec j a := by
  obtain ⟨j,s,hs,ht⟩ := turn hk (u.t+r.val)
  refine ⟨j,sin (r.val*θ k)*s, by rw [abs_mul,hs,mul_one]; exact chord_length hk ho r, ?_⟩
  rw [vec, mul_smul, ← ht, Nat.cast_add]
  have h1 : ((u.t:ℝ) + 2*r.val)*θ k = (u.t+(r.val:ℝ))*θ k + r.val*θ k := by ring
  have h2 : (u.t:ℝ)*θ k = (u.t+(r.val:ℝ))*θ k - r.val*θ k := by ring
  unfold Tile.side Tile.center
  rw [h1,h2]
  ext <;> simp [unit, sin_add, sin_sub, cos_add, cos_sub] <;> ring

lemma rad (hk : 5 ≤ k) : 0 ≤ radius k ∧ radius k ≤ 1 := by
  have h : θ k ≤ π/3 :=
    div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by exact_mod_cast (show 3 ≤ k by omega))
  have t := cos_le_cos_of_nonneg_of_le_pi (angle (by omega : 2 ≤ k)).1.le
    (by linarith [pi_pos] : π/3 ≤ π) h
  rw [cos_pi_div_three] at t
  have hh : 0 < 2*cos (θ k) := by linarith
  exact ⟨by unfold radius; positivity, (div_le_iff₀ hh).mpr (by linarith)⟩

lemma vertex_close (hk : 5 ≤ k) (u : Tile) (r : I k) : Close (u.vertex r) u.anchor := by
  have hh (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
      |radius k*x - y/2| ≤ 2 := by
    apply (abs_sub _ _).trans
    rw [abs_div, abs_mul, abs_of_nonneg (rad hk).1, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have := mul_le_of_le_one_right (rad hk).1 hx
    linarith [(rad hk).2]
  unfold Close Tile.vertex Tile.center
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul, unit]
  constructor
  · convert hh _ _ (abs_cos_le_one ((u.t+2*(r.val:ℝ)+1)*θ k)) (abs_cos_le_one (u.t*θ k)) using 2
    ring
  · convert hh _ _ (abs_sin_le_one ((u.t+2*(r.val:ℝ)+1)*θ k)) (abs_sin_le_one (u.t*θ k)) using 2
    ring

/-- An edge-to-edge assembly rooted at one contact. An extra contact that
closes a cycle need not be listed. No disjointness is required for the upper bound. -/
inductive Assembly (k : ℕ) : ℕ → Set Tile → Prop
| pair (u : Tile) : Assembly k 0 {u,u.opposite k}
| attach {m : ℕ} {S : Set Tile} (prev : Assembly k m S)
    {u : Tile} (hu : u ∈ S) (r : I k) : Assembly k (m+1) (insert (u.across r) S)

lemma Assembly.tree {S : Set Tile} (a : Assembly k m S) (hk : 2 ≤ k) (ho : Odd k) :
    Tree k m (Tile.anchor '' S) := by
  induction a with
  | pair u =>
    simpa [Tile.opposite] using Tree.start (k := k) u.anchor
  | @attach m S prev u hu r ih =>
    obtain ⟨j,b,hb,h⟩ := chord hk ho u r
    simp only [Set.image_insert_eq, Tile.across, h]
    exact ih.step (Set.mem_image_of_mem _ hu) j b hb

def region (k : ℕ) (S : Set Tile) := ⋃ u ∈ S, u.cell k

theorem upper {S : Set Tile} (hk : 5 ≤ k) (ho : Odd k) (a : Assembly k m S) :
    volume (hull (region k S)) ≤ ENNReal.ofReal (mainTerm k * m^2 + 16*m + 16) := by
  have h : 2 ≤ k := by omega
  let V := ⋃ u ∈ S, Set.range (u.vertex (k := k))
  have sub : hull (region k S) ⊆ hull V := by
    apply convexHull_min _ (convex_convexHull ℝ V)
    intro x hx
    obtain ⟨u,hu,hx⟩ := Set.mem_iUnion₂.mp hx
    exact convexHull_mono (s := Set.range (u.vertex (k := k))) (t := V)
      (Set.subset_iUnion₂ (s := fun u (_ : u ∈ S) => Set.range (u.vertex (k := k))) u hu) hx
  apply (measure_mono sub).trans
  apply (a.tree h ho).cover h V
  intro x hx
  obtain ⟨u,hu,⟨r,rfl⟩⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨_, Set.mem_image_of_mem _ hu, vertex_close hk u r⟩
end OddHulls
end
end

/- OddHulls/Result.lean -/
section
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
end
end

/- OddHulls/Support.lean -/
section
open Real
noncomputable section
namespace OddHulls
variable {k : ℕ}

def dot (u v : P) := u.1*v.1 + u.2*v.2
lemma dot_sub (u v w : P) : dot u (v-w) = dot u v - dot u w := by simp [dot]; ring
lemma dot_add (u v w : P) : dot u (v+w) = dot u v + dot u w := by simp [dot]; ring
lemma dot_scale (a : ℝ) (u v : P) : dot u (a • v) = a*dot u v := by simp [dot]; ring
lemma dot_neg (u v : P) : dot (-u) v = -dot u v := by simp [dot]; ring
lemma dot_unit (a b : ℝ) : dot (unit a) (unit b) = cos (b-a) := by
  simp [dot, unit, cos_sub]; ring

lemma inside_lt (s : Set P) (a b : ℝ) (h : ∀ x ∈ s, dot (unit a) x ≤ b)
    {x : P} (hx : x ∈ interior s) : dot (unit a) x < b := by
  let f (t : ℝ) := x + t • unit a
  have ht : Continuous f := by unfold f; fun_prop
  have hn : (0:ℝ) ∈ f ⁻¹' interior s := by simpa [f]
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage ht) _ hn
  have hm : f (ε/2) ∈ interior s := he (show ε/2 ∈ Metric.ball (0:ℝ) ε by
    simp [abs_of_pos hε]; linarith)
  have hh := h _ (interior_subset hm)
  simp [f,dot_add,dot_scale,dot_unit] at hh
  linarith

lemma vertex_bound (u : Tile) (v : P) {b : ℝ}
    (h : ∀ r : I k, dot v (u.vertex r) ≤ b) :
    ∀ x ∈ u.cell k, dot v x ≤ b := by
  have hc : Convex ℝ {x | dot v x ≤ b} := by
    intro x hx y hy s t hs ht hst
    change dot v (s • x+t • y) ≤ b
    rw [dot_add,dot_scale,dot_scale]
    calc
      _ ≤ s*b+t*b := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
      _ = b := by rw [← add_mul,hst,one_mul]
  exact fun x hx => convexHull_min (by rintro _ ⟨r,rfl⟩; exact h r) hc hx

lemma vertex_circ (hk : 5 ≤ k) (a : ℝ) (u : Tile) :
    ∀ x ∈ u.cell k, dot (unit a) x ≤ dot (unit a) (u.center k) + radius k := by
  apply vertex_bound
  intro r
  rw [Tile.vertex, dot_add, dot_scale,dot_unit]
  exact add_le_add le_rfl (mul_le_of_le_one_right (rad hk).1 (cos_le_one _))

lemma rad_id (hk : 5 ≤ k) : radius k * cos (θ k) = 1/2 := by
  have h : θ k < π/2 := div_lt_div_of_pos_left pi_pos (by norm_num)
    (by exact_mod_cast (show 2 < k by omega))
  have t := cos_pos_of_mem_Ioo (x := θ k)
    ⟨by linarith [(angle (by omega : 2 ≤ k)).1,pi_pos],h⟩
  unfold radius; field_simp

lemma radius_le (hk : 5 ≤ k) : radius k ≤ cos (θ k) := by
  have h : θ k ≤ π/4 := div_le_div_of_nonneg_left pi_pos.le (by norm_num)
    (by exact_mod_cast (show 4 ≤ k by omega))
  have t := cos_le_cos_of_nonneg_of_le_pi (angle (by omega : 2 ≤ k)).1.le
    (by linarith [pi_pos] : π/4 ≤ π) h
  rw [cos_pi_div_four] at t
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hh : 0 < cos (θ k) := by linarith [Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)]
  apply le_of_mul_le_mul_right _ hh
  rw [rad_id hk]
  nlinarith [sq_nonneg (cos (θ k)-√2/2), mul_nonneg (sub_nonneg.mpr t) (Real.sqrt_nonneg 2)]

lemma side_cos (hk : 5 ≤ k) (r j : I k) :
    cos ((2*(j.val:ℝ)+1-2*r.val)*θ k) ≤ cos (θ k) := by
  have hp := (angle (by omega : 2 ≤ k)).1
  have hπ := period (by omega : 2 ≤ k)
  have haux (x : ℝ) (h : θ k ≤ x) (g : x ≤ 2*π-θ k) : cos x ≤ cos (θ k) := by
    by_cases hx : x ≤ π
    · exact cos_le_cos_of_nonneg_of_le_pi hp.le hx h
    rw [← cos_two_pi_sub x]
    apply cos_le_cos_of_nonneg_of_le_pi hp.le <;> linarith
  have hj : (j.val:ℝ)+1 ≤ k := by exact_mod_cast j.isLt
  have hr : (r.val:ℝ)+1 ≤ k := by exact_mod_cast r.isLt
  have h1 := mul_le_mul_of_nonneg_right hj hp.le
  have h2 := mul_le_mul_of_nonneg_right hr hp.le
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) r.val) hp.le
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hp.le
  rcases le_or_gt r.val j.val with h|h
  · have he := mul_le_mul_of_nonneg_right (show (r.val:ℝ) ≤ j.val by exact_mod_cast h) hp.le
    apply haux <;> linarith
  · have he := mul_le_mul_of_nonneg_right (show (j.val:ℝ)+1 ≤ r.val by exact_mod_cast h) hp.le
    rw [← cos_neg]
    apply haux <;> linarith

def normal (u : Tile) (r : I k) := unit ((u.t+2*(r.val:ℝ))*θ k)
lemma support (hk : 5 ≤ k) (u : Tile) (r : I k) :
    ∀ x ∈ u.cell k, dot (normal u r) x ≤ dot (normal u r) (u.center k) + 1/2 := by
  apply vertex_bound
  intro j
  rw [Tile.vertex, dot_add, dot_scale, normal,dot_unit,
    show (u.t+2*(j.val:ℝ)+1)*θ k-(u.t+2*(r.val:ℝ))*θ k =
      (2*(j.val:ℝ)+1-2*r.val)*θ k by ring]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (side_cos hk r j) (rad hk).1).trans_eq (rad_id hk))

lemma sep (u v : Tile) {a b : ℝ}
    (h : ∀ x ∈ u.cell k, dot (unit a) x ≤ dot (unit a) (u.center k)+b)
    (g : ∀ x ∈ v.cell k, dot (-(unit a)) x ≤ dot (-(unit a)) (v.center k)+b)
    (ht : 2*b ≤ dot (unit a) (v.center k-u.center k)) :
    Disjoint (interior (u.cell k)) (interior (v.cell k)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have t := inside_lt _ _ _ h hx
  have s := g x (interior_subset hy)
  rw [dot_neg,dot_neg] at s
  rw [dot_sub] at ht
  linarith

lemma unit_pi (a : ℝ) : unit (a+π) = -unit a := by ext <;> simp [unit]
lemma far (hk : 5 ≤ k) (u v : Tile) (a : ℝ)
    (ht : 2*radius k ≤ dot (unit a) (v.center k-u.center k)) :
    Disjoint (interior (u.cell k)) (interior (v.cell k)) := by
  apply sep u v (vertex_circ hk a u) _ ht
  rw [← unit_pi]
  exact vertex_circ hk _ _

lemma anchor_mem (hk : 5 ≤ k) (u : Tile) : u.anchor ∈ u.cell k := by
  let a : I k := ⟨0, by omega⟩
  let b : I k := ⟨k-1, by omega⟩
  have ha : u.vertex a ∈ u.cell k := subset_convexHull ℝ _ ⟨a,rfl⟩
  have hb : u.vertex b ∈ u.cell k := subset_convexHull ℝ _ ⟨b,rfl⟩
  have hc : Convex ℝ (u.cell k) := convex_convexHull _ _
  have hh := hc ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h1 : (u.t+2*(a.val:ℝ)+1)*θ k = u.t*θ k+θ k := by simp [a]; ring
  have h2 : (u.t+2*(b.val:ℝ)+1)*θ k = u.t*θ k-θ k+2*π := by
    dsimp [b]; rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    linear_combination 2 * period (by omega : 2 ≤ k)
  convert hh using 1
  ext <;> simp only [Tile.vertex, h1, h2, Tile.center, unit, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub, Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    sin_two_pi,cos_two_pi,cos_add,cos_sub,sin_add,sin_sub]
  · linear_combination -cos (u.t*θ k) * rad_id hk
  · linear_combination -sin (u.t*θ k) * rad_id hk
end OddHulls
end
end

/- OddHulls/Chain.lean -/
section
open Real
noncomputable section
namespace OddHulls
variable {k : ℕ}

structure Steps (k : ℕ) (d : ℕ → ℕ) : Prop where
  zero : d 0 = 0
  bound : ∀ i, d i ≤ k
  step : ∀ i, d (i+1) = d i + 1 ∨ d i = d (i+1)+1

variable {d : ℕ → ℕ}

def arrow (k : ℕ) (d : ℕ → ℕ) (i : ℕ) := unit ((d i:ℝ)*θ k)

lemma arrow_bounds (hk : 5 ≤ k) {i : ℕ} (a : ℝ)
    (h : 2*|(d i:ℝ)-a| ≤ k) :
    0 ≤ dot (unit (a*θ k)) (arrow k d i) := by
  rw [arrow,dot_unit,← sub_mul,←cos_abs,abs_mul,abs_of_pos (angle (by omega : 2 ≤ k)).1]
  have hp := (angle (by omega : 2 ≤ k)).1.le
  apply cos_nonneg_of_neg_pi_div_two_le_of_le
  · linarith [mul_nonneg (abs_nonneg ((d i:ℝ)-a)) hp,pi_pos]
  · linarith [mul_le_mul_of_nonneg_right h hp,period (by omega : 2 ≤ k)]

lemma arrow_large (hk : 5 ≤ k) {i : ℕ} (a : ℝ)
    (h : |(d i:ℝ)-a| ≤ 1) :
    radius k ≤ dot (unit (a*θ k)) (arrow k d i) := by
  rw [arrow,dot_unit,← sub_mul,←cos_abs,abs_mul,abs_of_pos (angle (by omega : 2 ≤ k)).1]
  obtain ⟨h0,h1⟩ := angle (by omega : 2 ≤ k)
  exact (radius_le hk).trans (cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [pi_pos]) (mul_le_of_le_one_left h0.le h))

lemma projection (hk : 5 ≤ k) (s : Steps k d) {i j : ℕ} (hij : i+2 ≤ j) :
    ∃ a : ℝ, ∃ p : ℕ, i ≤ p ∧ p+1 < j ∧
      (∀ l, i ≤ l → l < j → 0 ≤ dot (unit a) (arrow k d l)) ∧
      radius k ≤ dot (unit a) (arrow k d p) ∧ radius k ≤ dot (unit a) (arrow k d (p+1)) := by
  by_cases h : ∃ p, i ≤ p ∧ p+1 < j ∧ ¬(2*d p ≤ k ↔ 2*d (p+1) ≤ k)
  · obtain ⟨p,hp,hp',h⟩ := h
    refine ⟨(k:ℝ)/2*θ k,p,hp,hp',?_,?_,?_⟩
    · intro l _ _
      apply arrow_bounds hk
      have ht : (d l:ℝ) ≤ k := by exact_mod_cast s.bound l
      have h₀ := Nat.cast_nonneg (α := ℝ) (d l)
      have : |(d l:ℝ) - k/2| ≤ k/2 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith
    · apply arrow_large hk
      have ha : (k:ℝ) ≤ 2*d p+2 := by exact_mod_cast (show k ≤ 2*d p+2 by have := s.step p; omega)
      have hb : 2*(d p:ℝ) ≤ k+2 := by exact_mod_cast (show 2*d p ≤ k+2 by have := s.step p; omega)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · apply arrow_large hk
      have ha : (k:ℝ) ≤ 2*d (p+1)+2 := by exact_mod_cast (show k ≤ 2*d (p+1)+2 by have := s.step p; omega)
      have hb : 2*(d (p+1):ℝ) ≤ k+2 := by exact_mod_cast (show 2*d (p+1) ≤ k+2 by have := s.step p; omega)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  · push Not at h
    have same (l : ℕ) (hl : i ≤ l) (hl' : l < j) : 2*d i ≤ k ↔ 2*d l ≤ k := by
      induction l,hl using Nat.le_induction with
      | base => rfl
      | succ l hle ih => exact (ih (by omega)).trans (h l hle hl')
    refine ⟨d i*θ k,i,le_rfl,by omega,?_,arrow_large hk _ (by simp),?_⟩
    · intro l hl hl'
      apply arrow_bounds hk
      have hx := same l hl hl'
      have ht : 2*(d l:ℝ) ≤ k+2*d i := by
        exact_mod_cast (show 2*d l ≤ k+2*d i by have := s.bound l; omega)
      have hu : 2*(d i:ℝ) ≤ k+2*d l := by
        exact_mod_cast (show 2*d i ≤ k+2*d l by have := s.bound i; omega)
      have : |(d l:ℝ) - d i| ≤ k/2 := abs_le.mpr ⟨by linarith,by linarith⟩
      linarith
    · apply arrow_large hk
      rcases s.step i with he|he
      · rw [he,Nat.cast_add,Nat.cast_one]; exact abs_le.mpr ⟨by linarith,by linarith⟩
      · have hh : (d i:ℝ) = d (i+1)+1 := by exact_mod_cast he
        exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma delta_chain (hk : 5 ≤ k) (s : Steps k d) (f : ℕ → P)
    (hf : ∀ i, f (i+1) = f i + arrow k d i) {i j : ℕ} (hij : i+2 ≤ j) :
    ∃ a : ℝ, 2*radius k ≤ dot (unit a) (f j-f i) := by
  obtain ⟨a,p,hp,hp',h,ha,hb⟩ := projection hk s hij
  have mono (x y : ℕ) (h1 : i ≤ x) (h2 : x ≤ y) (h3 : y ≤ j) :
      dot (unit a) (f x) ≤ dot (unit a) (f y) := by
    induction y,h2 using Nat.le_induction with
    | base => exact le_rfl
    | succ y hy ih =>
      rw [hf, dot_add]
      exact (ih (by omega)).trans (le_add_of_nonneg_right (h y (by omega) (by omega)))
  refine ⟨a, ?_⟩
  have h1 := mono i p le_rfl hp (by omega)
  have h2 := mono (p+2) j (by omega) (by omega) le_rfl
  rw [hf,hf,dot_add,dot_add] at h2
  rw [dot_sub]; linarith

def first : Tile := ⟨0,0⟩
def turnIndex (k : ℕ) (d : ℕ → ℕ) (i : ℕ) := if d i < d (i+1) then (k+1)/2 else (k-1)/2

/-- Select the exit port in each tile. The first attachment uses side zero. -/
def port (hk : 5 ≤ k) (d : ℕ → ℕ) : ℕ → I k
| 0 => ⟨0,by omega⟩
| i+1 => ⟨turnIndex k d i, by unfold turnIndex; split <;> omega⟩

def tile (hk : 5 ≤ k) (d : ℕ → ℕ) : ℕ → Tile
| 0 => first
| i+1 => (tile hk d i).across (port hk d i)

lemma enter (hk : 5 ≤ k) (u : Tile) (r : I k) :
    unit ((u.across r).t*θ k) = -normal u r := by
  rw [Tile.across, normal]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,period (by omega : 2 ≤ k)]
  rw [unit_pi]

lemma angle_tile (hk : 5 ≤ k) (ho : Odd k) (s : Steps k d) (i : ℕ) :
    (tile hk d i).t + 2*(port hk d i).val = d i + i*(2*k) := by
  induction i with
  | zero => simp [tile,first,port,s.zero]
  | succ i ih =>
    have h := s.step i
    obtain ⟨l,hl⟩ := ho
    rw [tile,Tile.across, Nat.succ_mul i (2*k)]
    rw [show (port hk d (i+1)).val = turnIndex k d i by rfl,turnIndex]
    dsimp only
    split <;> omega

lemma outgoing (hk : 5 ≤ k) (ho : Odd k) (s : Steps k d) (i : ℕ) :
    normal (tile hk d i) (port hk d i) = arrow k d i := by
  have hh : ((tile hk d i).t:ℝ) + 2*(port hk d i).val = d i + i*(2*(k:ℝ)) := by
    exact_mod_cast angle_tile hk ho s i
  rw [normal, hh, show (d i + i*(2*(k:ℝ))) * θ k = d i*θ k + i*(2*π) by
    linear_combination 2*(i:ℝ) * period (by omega : 2 ≤ k)]
  ext <;> simp [arrow,unit]

lemma center_step (hk : 5 ≤ k) (ho : Odd k) (s : Steps k d) (i : ℕ) :
    (tile hk d (i+1)).center k = (tile hk d i).center k + arrow k d i := by
  rw [tile,Tile.center,enter hk,← outgoing hk ho s i]
  change (tile hk d i).center k + (1/2:ℝ) • normal (tile hk d i) (port hk d i) -
    (1/2:ℝ) • (-normal (tile hk d i) (port hk d i)) = _
  module

lemma step_sep (hk : 5 ≤ k) (ho : Odd k) (s : Steps k d) (i : ℕ) :
    Disjoint (interior ((tile hk d i).cell k)) (interior ((tile hk d (i+1)).cell k)) := by
  let z : I k := ⟨0,by omega⟩
  have h1 := support hk (tile hk d i) (port hk d i)
  have h2 := support hk (tile hk d (i+1)) z
  have h3 : normal (tile hk d (i+1)) z = -arrow k d i := by
    rw [tile,← outgoing hk ho s i,← enter hk]
    simp [normal,z]
  rw [h3] at h2
  rw [outgoing hk ho s i] at h1
  apply sep _ _ h1 h2
  rw [center_step hk ho s,add_sub_cancel_left,arrow,dot_unit]
  norm_num

lemma chain_sep (hk : 5 ≤ k) (ho : Odd k) (s : Steps k d) {i j : ℕ} (hij : i < j) :
    Disjoint (interior ((tile hk d i).cell k)) (interior ((tile hk d j).cell k)) ∧
    (tile hk d i).center k ≠ (tile hk d j).center k := by
  by_cases h : j=i+1
  · subst j
    refine ⟨step_sep hk ho s i, ?_⟩
    intro he
    have hh : dot (arrow k d i) ((tile hk d (i+1)).center k - (tile hk d i).center k) = 1 := by
      rw [center_step hk ho s, add_sub_cancel_left,arrow,dot_unit,sub_self,cos_zero]
    rw [he,sub_self] at hh
    norm_num [dot] at hh
  obtain ⟨a,ha⟩ := delta_chain hk s (fun i => (tile hk d i).center k)
    (center_step hk ho s) (i := i) (j := j) (by omega)
  refine ⟨far hk _ _ a ha, ?_⟩
  intro he
  rw [he,sub_self] at ha
  have hp := rad_id hk
  simp [dot] at ha
  have : radius k = 0 := by linarith [(rad hk).1]
  rw [this] at hp; norm_num at hp

end OddHulls
end
end

/- OddHulls/Fan.lean -/
section
/-! Lower bound by a fan of triangles. The parallelogram lemmas are from
Pragyaan Gaur's PolyhexHull/HexArea.lean, MIT, see LICENSE-Gaur. -/
open Real Polyhex MeasureTheory Set
open scoped Pointwise
noncomputable section
namespace OddHulls
/-- The parallelogram `b + [0,1] u + [0,1] w`. -/
def rhombus (b u w : ℝ × ℝ) : Set (ℝ × ℝ) :=
  (fun st : ℝ × ℝ => b + st.1 • u + st.2 • w) '' (Icc 0 1 ×ˢ Icc 0 1)

/-- The linear map `(s, t) ↦ s u + t w`. -/
noncomputable def spanMap (u w : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight w

lemma spanMap_det (u w : ℝ × ℝ) : LinearMap.det (spanMap u w) = u.1 * w.2 - u.2 * w.1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, spanMap, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  ring

lemma volume_rhombus (b u w : ℝ × ℝ) :
    volume (rhombus b u w) = ENNReal.ofReal |u.1 * w.2 - u.2 * w.1| := by
  have : rhombus b u w = (fun p => b + p) '' (spanMap u w '' (Icc 0 1 ×ˢ Icc 0 1)) := by
    rw [rhombus, image_image]
    congr 1
    funext st
    simp [spanMap, add_assoc]
  rw [this, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, spanMap_det,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp


def triangle (u w : P) := hull {0,u,w}

lemma tri_mem (u w : P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 1) :
    a • u + b • w ∈ triangle u w := by
  have h0 : (0:P) ∈ triangle u w := subset_convexHull ℝ _ (by simp)
  have hu : u ∈ triangle u w := subset_convexHull ℝ _ (by simp)
  have hw : w ∈ triangle u w := subset_convexHull ℝ _ (by simp)
  have hc : Convex ℝ (triangle u w) := convex_convexHull _ _
  by_cases h : a+b=0
  · simpa [show a = 0 by linarith, show b = 0 by linarith] using h0
  have h1 : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  have hh := hc hu hw (div_nonneg ha h1.le) (div_nonneg hb h1.le)
    (by rw [← add_div, div_self h])
  have tt := hc hh h0 (show 0 ≤ a+b by linarith) (show 0 ≤ 1-(a+b) by linarith) (by ring)
  simpa [smul_add,smul_smul,mul_div_cancel₀ _ h] using tt

lemma tri_area (u w : P) :
    ENNReal.ofReal (det2 u w / 2) ≤ volume (triangle u w) := by
  let T := triangle u w
  let R := (fun x => u+w-x) ⁻¹' T
  have sub : rhombus 0 u w ⊆ T ∪ R := by
    rintro _ ⟨⟨a,b⟩,⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩,rfl⟩
    simp only [zero_add]
    by_cases h : a+b ≤ 1
    · exact Or.inl (tri_mem u w ha hb h)
    · right
      change u+w-(a • u+b • w) ∈ T
      rw [show u+w-(a • u+b • w) = (1-a) • u+(1-b) • w by module]
      exact tri_mem u w (by linarith) (by linarith) (by linarith)
  have hr : volume R = volume T := by
    change volume ((fun x : P => -x) ⁻¹' ((fun y => u+w+y) ⁻¹' T)) = _
    rw [Measure.measure_preimage_neg,measure_preimage_add]
  have hm := (measure_mono (μ := volume) sub).trans (measure_union_le _ _)
  rw [volume_rhombus,hr] at hm
  by_cases h : ENNReal.ofReal (det2 u w / 2) ≤ volume T
  · exact h
  have h0 : 0 ≤ det2 u w / 2 := by
    by_contra! h'
    simp [ENNReal.ofReal_of_nonpos h'.le] at h
  apply False.elim
  have hn := lt_of_not_ge h
  have hh := ENNReal.add_lt_add hn hn
  rw [← ENNReal.ofReal_add h0 h0, add_halves] at hh
  exact hh.not_ge ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans hm)

lemma line_zero (u : P) (hu : u ≠ 0) :
    volume {x : P | det2 u x = 0} = 0 := by
  rw [← volume_image_align hu]
  apply measure_mono_null (t := Set.univ ×ˢ ({0} : Set ℝ))
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨trivial, by simpa using (show det2 u x = 0 from hx)⟩
  · rw [Measure.volume_eq_prod,Measure.prod_prod]; simp

lemma detHull (v : P) {s : Set P} (ha : ∀ x ∈ s, det2 v x ≤ 0) :
    ∀ x ∈ hull s, det2 v x ≤ 0 := by
  have h : Convex ℝ {x | det2 v x ≤ 0} := by
    intro x hx y hy a b ha' hb _ 
    change det2 v (a • x + b • y) ≤ 0
    rw [show det2 v (a • x + b • y) = a*det2 v x+b*det2 v y by simp [det2]; ring]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha' hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
  exact fun _ hm => convexHull_min (t := {x | det2 v x ≤ 0}) (fun x hx => ha x hx) h hm

lemma fan_step (u w : P) {S : Set P} (z : (0:P) ∈ S) (hu : u ∈ S)
    (h : ∀ x ∈ S, det2 u x ≤ 0) (hw : 0 ≤ det2 u w) :
    volume (hull S) + ENNReal.ofReal (det2 u w / 2) ≤ volume (hull (insert w S)) := by
  have hs : hull S ⊆ hull (insert w S) := convexHull_mono (Set.subset_insert _ _)
  by_cases h0 : u = 0
  · simp [h0,det2]; exact measure_mono hs
  have ht : triangle u w ⊆ hull (insert w S) := by
    apply convexHull_mono
    rintro x (rfl|rfl|rfl) <;> simp [z,hu]
  have hh : ∀ x ∈ triangle u w, det2 (-u) x ≤ 0 := by
    apply detHull
    rintro x (rfl|rfl|rfl) <;> simp [det2] <;> unfold det2 at hw <;> nlinarith
  have hd : AEDisjoint volume (hull S) (triangle u w) := by
    apply measure_mono_null _ (line_zero u h0)
    rintro x ⟨hx,hx'⟩
    have a := detHull u h x hx
    have b := hh x hx'
    change det2 u x = 0
    simp [det2] at a b ⊢
    linarith
  have hm : MeasurableSet (triangle u w) :=
    ((Set.toFinite ({0,u,w} : Set P)).isCompact_convexHull ℝ).isClosed.measurableSet
  apply (add_le_add le_rfl (tri_area u w)).trans
  rw [← measure_union₀ hm.nullMeasurableSet hd]
  exact measure_mono (union_subset hs ht)

open Finset
def walk (v : ℕ → P) (j : ℕ) := ∑ i ∈ Finset.range j, v i
def pairs (v : ℕ → P) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |det2 (v i) (v j)|
def pts (v : ℕ → P) (n : ℕ) := walk v '' Set.Iic n

lemma walk_succ (v : ℕ → P) (j : ℕ) : walk v (j+1) = walk v j + v j :=
  sum_range_succ _ _

lemma det_walk (v : ℕ → P) (j : ℕ) (p : P) :
    det2 (walk v j) p = ∑ i ∈ Finset.range j, det2 (v i) p := by
  induction j with
  | zero => simp [walk,det2]
  | succ j ih => rw [walk_succ, sum_range_succ, ← ih]; simp [det2]; ring

lemma det_flip (u w : P) : det2 u w = -det2 w u := by unfold det2; ring

lemma fan (v : ℕ → P) {n : ℕ} (h : ∀ i j, i < j → j < n → 0 ≤ det2 (v i) (v j)) :
    ENNReal.ofReal (pairs v n / 4) ≤ volume (hull (pts v n)) := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    have h1 (j : ℕ) (hj : j ≤ n) (m : ℕ) (hm : j ≤ m) (hm' : m ≤ n) :
        0 ≤ det2 (walk v j) (v m) := by
      rw [det_walk]
      exact sum_nonneg fun i hi => h i m (lt_of_lt_of_le (mem_range.mp hi) hm) (by omega)
    have h2 (j : ℕ) (hj : j ≤ n) : det2 (walk v n) (walk v j) ≤ 0 := by
      rw [show n = j+(n-j) from (Nat.add_sub_of_le hj).symm, det_walk, sum_range_add, ← det_walk]
      have he : det2 (walk v j) (walk v j) = 0 := by simp [det2,mul_comm]
      rw [he, zero_add]
      apply sum_nonpos
      intro i hi
      rw [det_flip]
      exact neg_nonpos.mpr (h1 j hj _ (by omega) (by have := mem_range.mp hi; omega))
    have h3 := h1 n le_rfl n le_rfl le_rfl
    have h4 : det2 (walk v n) (walk v (n+1)) = det2 (walk v n) (v n) := by
      rw [walk_succ]; simp [det2]; ring
    have ht := fan_step (walk v n) (walk v (n+1)) (S := pts v n)
      ⟨0, Nat.zero_le _, by simp [walk]⟩ ⟨n,Set.mem_Iic.mpr le_rfl,rfl⟩
      (by rintro _ ⟨j,hj,rfl⟩; exact h2 j hj) (h4.symm ▸ h3)
    have hp : pts v (n+1) = insert (walk v (n+1)) (pts v n) := by
      have hi : Set.Iic (n+1) = insert (n+1) (Set.Iic n) := by
        ext i; simp; omega
      rw [pts,hi,Set.image_insert_eq]; rfl
    have he : pairs v (n+1) = pairs v n + 2*det2 (walk v n) (v n) := by
      have hs (i : ℕ) : |det2 (v n) (v i)| = |det2 (v i) (v n)| := by
        rw [det_flip, abs_neg]
      have hx : (∑ i ∈ Finset.range n, |det2 (v i) (v n)|) = det2 (walk v n) (v n) := by
        rw [det_walk]
        exact sum_congr rfl fun i hi => abs_of_nonneg (h i n (mem_range.mp hi) (by omega))
      unfold pairs
      rw [sum_range_succ]
      simp only [sum_range_succ, sum_add_distrib, hs, hx,
        show det2 (v n) (v n) = 0 by simp [det2,mul_comm], abs_zero]
      ring
    rw [hp,he,show (pairs v n + 2*det2 (walk v n) (v n))/4 =
        pairs v n/4 + det2 (walk v n) (v n)/2 by ring,
      ENNReal.ofReal_add (by unfold pairs; positivity) (by positivity)]
    rw [h4] at ht
    exact (add_le_add (ih (fun i j hij hj => h i j hij (by omega))) le_rfl).trans ht

def ray (k : ℕ) (l : ℝ) (i : ℕ) := l • unit ((i+1/2:ℝ)*θ k)
lemma det_ray (k : ℕ) (l : ℝ) (i j : ℕ) :
    det2 (ray k l i) (ray k l j) = l^2 * sin (((j:ℝ)-i)*θ k) := by
  rw [show ((j:ℝ)-i)*θ k = (j+1/2:ℝ)*θ k - (i+1/2:ℝ)*θ k by ring, sin_sub]
  simp [det2,ray,unit]; ring

theorem arc_area {k : ℕ} (hk : 2 ≤ k) (l : ℝ) :
    ENNReal.ofReal (l^2*k*cot (θ k/2)/4) ≤ volume (hull (pts (ray k l) k)) := by
  have h : pairs (ray k l) k = l^2*k*cot (θ k/2) := by
    unfold pairs
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ _ : I k, l^2*cot (θ k/2) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← Fin.sum_univ_eq_sum_range, ← rows hk i, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [det_ray, abs_mul,abs_of_nonneg (sq_nonneg l), Ksym]; rfl
      _ = _ := by simp [I]; ring
  rw [← h]
  apply fan
  intro i j hij hj
  rw [det_ray]
  apply mul_nonneg (sq_nonneg _)
  have hp := (angle hk).1
  apply sin_nonneg_of_nonneg_of_le_pi
  · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hij.le)) hp.le
  · apply le_trans _ (period hk).le
    apply mul_le_mul_of_nonneg_right _ hp.le
    have : (j:ℝ) ≤ k := by exact_mod_cast hj.le
    linarith [Nat.cast_nonneg (α := ℝ) i]
end OddHulls
end
end

/- OddHulls/Zigzag.lean -/
section
open Real
noncomputable section
namespace OddHulls
variable {k B : ℕ} {d : ℕ → ℕ}

def patch (hk : 5 ≤ k) (d : ℕ → ℕ) (m : ℕ) := tile hk d '' Set.Iic (m+1)

lemma assembled (hk : 5 ≤ k) (d : ℕ → ℕ) (m : ℕ) : Assembly k m (patch hk d m) := by
  induction m with
  | zero =>
    have he : Set.Iic (0+1:ℕ) = {0,1} := by ext i; simp; omega
    have h : tile hk d 1 = first.opposite k := by
      simp [tile,first,port,Tile.across,Tile.opposite,Tile.side,Tile.center]
    rw [patch, he, Set.image_insert_eq, Set.image_singleton, h, tile]
    exact Assembly.pair _
  | succ m ih =>
    have he : Set.Iic (m+1+1) = insert (m+1+1) (Set.Iic (m+1)) := by ext i; simp; omega
    rw [patch,he,Set.image_insert_eq,tile]
    exact ih.attach (u := tile hk d (m+1)) ⟨m+1,Set.mem_Iic.mpr le_rfl,rfl⟩ _

lemma legal_patch (hk : 5 ≤ k) (ho : Odd k) (s : Steps k d) (m : ℕ) :
    Legal k (m+2) (patch hk d m) := by
  have hin : Function.Injective (tile hk d) := by
    intro i j h
    rcases lt_trichotomy i j with he|he|he
    · exact ((chain_sep hk ho s he).2 (congrArg (fun u : Tile => u.center k) h)).elim
    · exact he
    · exact ((chain_sep hk ho s he).2 (congrArg (fun u : Tile => u.center k) h.symm)).elim
  refine ⟨by omega, by simpa using assembled hk d m, ?_, ?_⟩
  · rw [patch,Set.ncard_image_of_injective _ hin,
        show Set.Iic (m+1) = ↑(Finset.range (m+2)) by ext i; simp; omega,
        Set.ncard_coe_finset, Finset.card_range]
  · rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ h
    rcases lt_or_gt_of_ne (ne_of_apply_ne _ h) with he|he
    · exact (chain_sep hk ho s he).1
    · exact (chain_sep hk ho s he).1.symm

/-- The last run can be prolonged to get exactly the desired number of cells. -/
def block (k B i : ℕ) := min (i/B) (k-1)
def zig (k B i : ℕ) := block k B i + (i+block k B i)%2

lemma transition (hk : 5 ≤ k) (hb : Odd B) (i : ℕ) :
    (zig k B i = block k B i ∧ zig k B (i+1) = block k B i + 1) ∨
    (zig k B i = block k B i + 1 ∧ zig k B (i+1) = block k B i) := by
  obtain ⟨b,hb⟩ := hb
  have hp : 0 < B := by omega
  have hm := Nat.mod_lt i hp
  have he := Nat.div_add_mod i B
  by_cases h : i%B+1 < B
  · have ht : (i+1)/B = i/B := by
      rw [show i+1 = i%B+1 + B*(i/B) by omega, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt h,zero_add]
    unfold zig block
    rw [ht]
    omega
  · have ht : i+1 = B*(i/B+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have ht' : (i+1)/B = i/B+1 := by
      conv_lhs => arg 1; rw [ht]
      exact Nat.mul_div_cancel_left _ hp
    have hr : i+1 = 2*(b*(i/B+1))+(i/B+1) := by
      linear_combination (norm := ring) ht + (i/B+1)*hb
    unfold zig block
    rw [ht']
    omega

lemma zig_steps (hk : 5 ≤ k) (hb : Odd B) : Steps k (zig k B) := by
  refine ⟨by simp [zig,block], fun i => ?_, fun i => ?_⟩
  · unfold zig block; omega
  · have := transition hk hb i; omega

lemma middle (hk : 5 ≤ k) (ho : Odd k) (s : Steps k d) (i : ℕ) :
    (tile hk d (i+2)).anchor = (tile hk d (i+1)).anchor +
      (1/2:ℝ) • (arrow k d i + arrow k d (i+1)) := by
  have he (j : ℕ) : (tile hk d (j+1)).anchor =
      (tile hk d j).center k + (1/2:ℝ) • arrow k d j := by
    rw [tile, ← outgoing hk ho s j]; rfl
  rw [he (i+1),he i,center_step hk ho s]; module

lemma avg (k i : ℕ) : (1/2:ℝ) • (unit (i*θ k) + unit (((i:ℝ)+1)*θ k)) =
    ray k (C k) i := by
  let t := (i+1/2:ℝ)*θ k
  rw [show (i:ℝ)*θ k = t-θ k/2 by unfold t; ring,
    show ((i:ℝ)+1)*θ k = t+θ k/2 by unfold t; ring]
  change _ = (C k) • unit t
  ext <;> simp [unit,cos_add,cos_sub,sin_add,sin_sub,C] <;> ring

lemma anchor_step (hk : 5 ≤ k) (ho : Odd k) (hb : Odd B) (i : ℕ) :
    (tile hk (zig k B) (i+2)).anchor = (tile hk (zig k B) (i+1)).anchor +
      ray k (C k) (block k B i) := by
  rw [middle hk ho (zig_steps hk hb)]
  unfold arrow
  rcases transition hk hb i with ⟨h,g⟩ | ⟨h,g⟩
  · rw [h,g,Nat.cast_add,Nat.cast_one,avg]
  · rw [h,g,Nat.cast_add,Nat.cast_one,add_comm (unit _),avg]

lemma corners (hk : 5 ≤ k) (ho : Odd k) (hb : Odd B) {j : ℕ} (hj : j ≤ k) :
    (tile hk (zig k B) (B*j+1)).anchor = walk (ray k (B*C k)) j := by
  induction j with
  | zero => simp [tile,Tile.across, Tile.side,Tile.center,first,port,walk]
  | succ j ih =>
    have hh (a : ℕ) (ha : a ≤ B) :
        (tile hk (zig k B) (B*j+a+1)).anchor =
        walk (ray k (B*C k)) j + (a:ℝ) • ray k (C k) j := by
      induction a with
      | zero => simpa using ih (by omega)
      | succ a ht =>
        have hblock : block k B (B*j+a) = j := by
          rw [block, Nat.add_comm, Nat.add_mul_div_left _ _ (by obtain ⟨l,h⟩ := hb; omega),
            Nat.div_eq_of_lt (by omega : a < B), zero_add,min_eq_left (by omega)]
        rw [← Nat.add_assoc (B*j) a 1,anchor_step hk ho hb (B*j+a),hblock,
          ht (by omega), Nat.cast_succ,add_smul,one_smul,add_assoc]
    rw [Nat.mul_succ,hh B le_rfl,walk_succ,ray,ray,smul_smul]

theorem zig_area (hk : 5 ≤ k) (ho : Odd k) (hb : Odd B) {m : ℕ} (hm : B*k ≤ m) :
    ENNReal.ofReal ((B*C k)^2*k*cot (θ k/2)/4) ≤
      MeasureTheory.volume (hull (region k (patch hk (zig k B) m))) := by
  apply (arc_area (by omega : 2 ≤ k) (B*C k)).trans
  apply MeasureTheory.measure_mono
  apply convexHull_mono
  rintro _ ⟨j,hj,rfl⟩
  change j ≤ k at hj
  rw [← corners hk ho hb hj]
  apply Set.mem_iUnion₂.mpr
  exact ⟨_, ⟨B*j+1, Set.mem_Iic.mpr (Nat.succ_le_succ ((Nat.mul_le_mul_left B hj).trans hm)),rfl⟩,
    anchor_mem hk _⟩
end OddHulls
end
end

/- OddHulls.lean -/
section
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
end
end

/- Audit.lean -/
section
/-! A second elaboration of the target. Keep it separate from the proof files.
The unit-area divisor, admissibility, supremum, and trigonometric coefficient
are expanded here so that changes in those definitions can be detected. -/

open Filter Asymptotics Real MeasureTheory
open OddHulls

theorem checked_statement (k : ℕ) (hk : 5 ≤ k) (ho : Odd k) :
    (fun n : ℕ =>
      sSup {x : ℝ | ∃ S : Set Tile,
          (2 ≤ n ∧ Assembly k (n-2) S ∧ S.ncard = n ∧
            S.Pairwise (fun a b => Disjoint (interior (a.cell k)) (interior (b.cell k)))) ∧
          (volume (convexHull ℝ (⋃ u ∈ S, u.cell k))).toReal /
            ((k:ℝ) * tan (π/k) / 4) = x} -
        ((cos (π/(2*k)))^2 * cot (π/k) * cot (π/(2*k)) / (k:ℝ)^2) * (n:ℝ)^2)
      =O[atTop] (fun n : ℕ => (n:ℝ)) :=
  OddHulls.asymptotic hk ho

#print OddHulls.Tile.vertex
#print OddHulls.Tile.center
#print OddHulls.Tile.across
#print OddHulls.Assembly
#check OddHulls.asymptotic
#print axioms OddHulls.maximum_upper
#print axioms OddHulls.maximum_lower
#print axioms OddHulls.legal_patch
#print axioms OddHulls.asymptotic
#print axioms checked_statement
end
