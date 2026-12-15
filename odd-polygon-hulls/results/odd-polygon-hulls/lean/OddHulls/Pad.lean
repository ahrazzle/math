import OddHulls.Tree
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
