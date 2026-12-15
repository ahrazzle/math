import OddHulls.Cells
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
