module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Widths of real slices from component masses of a colored tree. -/
@[expose] public section
open MeasureTheory
namespace PerfectPolycubes

variable {ι : Type*}

/-- One support inequality of a component. -/
structure Row (ι : Type*) where
  i : ι
  j : ι
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b

def Row.holds (r : Row ι) (x : ι → ℝ) : Prop :=
  r.c ≤ r.a * x r.i - r.b * x r.j

/-- Any number of support constraints and individual lower and upper bounds. -/
structure System (ι : Type*) where
  lo : ι → ℝ
  hi : ι → ℝ
  rows : Set (Row ι)

def feasible (p : System ι) : Set (ι → ℝ) :=
  Set.Icc p.lo p.hi ∩ ⋂ r ∈ p.rows, {x | r.holds x}

theorem satisfies {p : System ι} {x : ι → ℝ} :
    x ∈ feasible p ↔ x ∈ Set.Icc p.lo p.hi ∧ ∀ r ∈ p.rows, r.holds x := by
  simp [feasible]

theorem compact (p : System ι) : IsCompact (feasible p) := by
  apply isCompact_Icc.inter_right
  apply isClosed_iInter
  intro r
  apply isClosed_iInter
  intro _
  exact isClosed_le continuous_const ((continuous_const.mul (continuous_apply r.i)).sub
    (continuous_const.mul (continuous_apply r.j)))

theorem join {p : System ι} {x y : ι → ℝ}
    (hx : x ∈ feasible p) (hy : y ∈ feasible p) : x ⊔ y ∈ feasible p := by
  obtain ⟨⟨lx,ux⟩,h⟩ := satisfies.mp hx
  obtain ⟨⟨_,uy⟩,k⟩ := satisfies.mp hy
  refine satisfies.mpr ⟨⟨lx.trans le_sup_left, sup_le ux uy⟩, ?_⟩
  intro r hr
  change r.c ≤ r.a * (x r.i ⊔ y r.i) - r.b * (x r.j ⊔ y r.j)
  rcases le_total (x r.j) (y r.j) with hj|hj
  · rw [sup_eq_right.mpr hj]
    exact le_trans (k r hr) (sub_le_sub (mul_le_mul_of_nonneg_left le_sup_right r.ha) le_rfl)
  · rw [sup_eq_left.mpr hj]
    exact le_trans (h r hr) (sub_le_sub (mul_le_mul_of_nonneg_left le_sup_left r.ha) le_rfl)

theorem meet {p : System ι} {x y : ι → ℝ}
    (hx : x ∈ feasible p) (hy : y ∈ feasible p) : x ⊓ y ∈ feasible p := by
  obtain ⟨⟨lx,ux⟩,h⟩ := satisfies.mp hx
  obtain ⟨⟨ly,_⟩,k⟩ := satisfies.mp hy
  refine satisfies.mpr ⟨⟨le_inf lx ly, inf_le_left.trans ux⟩, ?_⟩
  intro r hr
  change r.c ≤ r.a * (x r.i ⊓ y r.i) - r.b * (x r.j ⊓ y r.j)
  rcases le_total (x r.i) (y r.i) with hi|hi
  · rw [inf_eq_left.mpr hi]
    exact le_trans (h r hr) (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left inf_le_left r.hb))
  · rw [inf_eq_right.mpr hi]
    exact le_trans (k r hr) (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left inf_le_right r.hb))

variable [Fintype ι]

def score (t x : ι → ℝ) := ∑ i, t i * x i

noncomputable def width (p : System ι) (t : ι → ℝ) : ℝ :=
  sSup (score t '' feasible p) - sInf (score t '' feasible p)

noncomputable def spanAt (p : System ι) (i : ι) : ℝ :=
  sSup ((fun x => x i) '' feasible p) - sInf ((fun x => x i) '' feasible p)

theorem extrema (p : System ι) (h : (feasible p).Nonempty) :
    (∃ u, IsGreatest (feasible p) u) ∧ (∃ l, IsLeast (feasible p) l) := by
  have hc : Continuous (fun x : ι → ℝ => ∑ i, x i) :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  constructor
  · obtain ⟨u, hu, hm⟩ := (compact p).exists_isMaxOn h hc.continuousOn
    refine ⟨u, hu, ?_⟩
    intro x hx i
    by_contra! bad
    have hs : ∑ j, u j < ∑ j, (x ⊔ u) j := by
      apply Finset.sum_lt_sum
      · intro j _
        exact le_sup_right (a := x j)
      · exact ⟨i, Finset.mem_univ _, bad.trans_le le_sup_left⟩
    exact hs.not_ge (hm (join hx hu))
  · obtain ⟨l, hl, hm⟩ := (compact p).exists_isMinOn h hc.continuousOn
    refine ⟨l, hl, ?_⟩
    intro x hx i
    by_contra! bad
    have hs : ∑ j, (x ⊓ l) j < ∑ j, l j := by
      apply Finset.sum_lt_sum
      · intro j _
        exact inf_le_right (a := x j)
      · exact ⟨i, Finset.mem_univ _, lt_of_le_of_lt inf_le_left bad⟩
    exact hs.not_ge (hm (meet hx hl))


theorem width_linear (p : System ι) (h : (feasible p).Nonempty)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    width p t = ∑ i, t i * spanAt p i := by
  obtain ⟨⟨u, hu, up⟩, ⟨l, hl, down⟩⟩ := extrema p h
  have su : IsGreatest (score t '' feasible p) (score t u) := by
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (up hx i) (ht i)
  have sl : IsLeast (score t '' feasible p) (score t l) := by
    refine ⟨⟨l, hl, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (down hx i) (ht i)
  rw [width, su.csSup_eq, sl.csInf_eq, score, score, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have pu : IsGreatest ((fun x => x i) '' feasible p) (u i) := by
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact up hx i
  have pl : IsLeast ((fun x => x i) '' feasible p) (l i) := by
    refine ⟨⟨l, hl, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact down hx i
  rw [spanAt, pu.csSup_eq, pl.csInf_eq, mul_sub]

theorem integral_width {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Ω → System ι) (h : ∀ y, (feasible (P y)).Nonempty)
    (measured : ∀ i, Integrable (fun y => spanAt (P y) i) μ)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∫ y, width (P y) t ∂μ) = ∑ i, t i * (∫ y, spanAt (P y) i ∂μ) := by
  simp_rw [fun y => width_linear (P y) (h y) t ht]
  rw [integral_finsetSum _ (fun i _ => (measured i).const_mul (t i))]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _



/-- A nonnegative concave function on the whole ray is nondecreasing.
Concavity is written without dividing by the sum of the weights. -/
theorem on_ray (f : ℝ → ℝ) (hn : ∀ a, 0 ≤ a → 0 ≤ f a)
    (hc : ∀ x z y k : ℝ, 0 ≤ x → 0 ≤ z → 0 ≤ k →
      k*x+z = (k+1)*y → k*f x+f z ≤ (k+1)*f y)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
  by_contra! h
  have hd : 0 < f x - f y := sub_pos.mpr h
  let k := (f y + 1)/(f x - f y)
  have hk : 0 ≤ k := div_nonneg (by linarith [hn y (hx.trans hxy)]) hd.le
  have hid : k * (f x - f y) = f y + 1 := div_mul_cancel₀ _ hd.ne'
  let z := y + k*(y-x)
  have hz : 0 ≤ z := add_nonneg (hx.trans hxy) (mul_nonneg hk (sub_nonneg.mpr hxy))
  have hl := hc x z y k hx hz hk (by dsimp [z]; ring)
  nlinarith only [hid, hl, hn z hz]

/-- Deficits measured on a family of nonnegative edge lengths. -/
theorem contraction [DecidableEq ι] (D : (ι → ℝ) → ℝ)
    (hn : ∀ w, (∀ i, 0 ≤ w i) → 0 ≤ D w)
    (hc : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∀ i : ι, ∀ x z y k : ℝ,
      0 ≤ x → 0 ≤ z → 0 ≤ k → k*x+z = (k+1)*y →
      k*D (Function.update w i x) + D (Function.update w i z) ≤
      (k+1)*D (Function.update w i y))
    (u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : u ≤ v) :
    D u ≤ D v := by
  let w := fun (s : Finset ι) (i : ι) => if i ∈ s then v i else u i
  have h : ∀ s, D u ≤ D (w s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      have hw : ∀ j, 0 ≤ w s j := by
        intro j
        dsimp [w]
        split
        · exact (hu j).trans (hv j)
        · exact hu j
      let f := fun a => D (Function.update (w s) i a)
      have hf : ∀ a, 0 ≤ a → 0 ≤ f a := by
        intro a ha
        apply hn
        intro j
        by_cases hj : j = i
        · simpa [hj] using ha
        · simpa [hj] using hw j
      have he : Function.update (w s) i (v i) = w (insert i s) := by
        funext j
        by_cases hj : j = i
        · simp [w,hj]
        · simp [w,hj]
      have ha : Function.update (w s) i (u i) = w s := by
        funext j
        by_cases hj : j = i
        · simp [w,hj,hi]
        · simp [hj]
      have hle := on_ray f hf (hc (w s) hw i) (hu i) (hv i)
      dsimp [f] at hle
      rw [he,ha] at hle
      exact ih.trans hle
  simpa [w] using h Finset.univ

/-- Core size after deleting all edges in a source direction. -/
theorem size_bound {k d m : ℕ} (steps : m ≤ k+1 + 2*k + (4*(d-1)-3*k))
    (nontrivial : k ≤ d-1) (hd : 2 ≤ d) : m ≤ 4*d - 3 := by
  omega

end PerfectPolycubes

