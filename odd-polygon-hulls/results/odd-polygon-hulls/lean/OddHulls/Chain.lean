import OddHulls.Support
import OddHulls.Result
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
