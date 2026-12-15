import OddHulls.Fan
import OddHulls.Chain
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
