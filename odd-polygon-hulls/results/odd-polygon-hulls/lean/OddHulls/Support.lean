import OddHulls.Cells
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
