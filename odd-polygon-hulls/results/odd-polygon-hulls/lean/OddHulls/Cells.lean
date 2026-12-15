import OddHulls.Pad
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
