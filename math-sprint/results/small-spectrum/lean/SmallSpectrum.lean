module
public import Scalar69
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Discrete support estimates for the small spectrum

The first part proves the width estimate for the support samples in one
signed coordinate. This proof only uses discrete concavity. The integration
between integer heights and the geometric application are in the manuscript.
-/

@[expose] public section
namespace SmallSpectrum
open Finset

/-- The symmetric chord inequality at integer heights. -/
def Chords (F : ℕ → ℝ) (h : ℕ) : Prop :=
  ∀ i j k l : ℕ, i ≤ k → k ≤ j → i ≤ l → l ≤ j → j ≤ h → k+l = i+j →
    F i + F j ≤ F k + F l

/-- Support heights of the layer polygons are bounded at both endpoints. -/
def Majorizes (F : ℕ → ℝ) (s : ℕ → ℤ) (h : ℕ) : Prop :=
  ∀ i < h, (s i : ℝ) ≤ F i ∧ (s i : ℝ) ≤ F (i+1)

def gain (F : ℕ → ℝ) (s : ℕ → ℤ) (i : ℕ) : ℝ :=
  F i + F (i+1) - 2 * s i

def missed (s : ℕ → ℤ) (M : ℤ) (i : ℕ) : ℝ :=
  if s i < M then 1 else 0

/-- Reflection of a sum over a nonempty half-open interval. -/
lemma reflect_sum (g : ℕ → ℝ) {a b : ℕ} (hab : a < b) :
    ∑ i ∈ Ico a b, g (a+b-1-i) = ∑ i ∈ Ico a b, g i := by
  rw [sum_Ico_reflect g a (show b ≤ a+b-1+1 by omega)]
  rw [show a+b-1+1-b=a by omega, show a+b-1+1-a=b by omega]

/-- Paired slabs below a rising chord give at least one unit per slab. -/
lemma rising {F : ℕ → ℝ} {s : ℕ → ℤ} {h a b : ℕ} {M : ℤ}
    (hc : Chords F h) (hab : a < b) (hbh : b ≤ h)
    (ha : (s a : ℝ) ≤ F a) (hb : (s a : ℝ) + 1 ≤ F b)
    (hs : ∀ i ∈ Ico a b, s i ≤ s a) :
    ∑ i ∈ Ico a b, missed s M i ≤ ∑ i ∈ Ico a b, gain F s i := by
  have pairs : ∑ i ∈ Ico a b, (missed s M i + missed s M i) ≤
      ∑ i ∈ Ico a b, (gain F s i + gain F s (a+b-1-i)) := by
    apply sum_le_sum
    intro i hi
    let j := a+b-1-i
    have hi' := mem_Ico.mp hi
    have hj : j ∈ Ico a b := mem_Ico.mpr (by unfold j; omega)
    have hj' := mem_Ico.mp hj
    have he : i+j+1=a+b := by unfold j; omega
    have h1 := hc a b i (j+1) (by omega) (by omega) (by omega) (by omega) hbh (by omega)
    have h2 := hc a b (i+1) j (by omega) (by omega) (by omega) (by omega) hbh (by omega)
    have hi0 : (s i : ℝ) ≤ s a := by exact_mod_cast hs i hi
    have hj0 : (s j : ℝ) ≤ s a := by exact_mod_cast hs j hj
    have hm : missed s M i ≤ 1 := by unfold missed; split <;> norm_num
    change _ ≤ gain F s i + gain F s j
    unfold gain
    linarith
  rw [sum_add_distrib, sum_add_distrib, reflect_sum _ hab] at pairs
  linarith

/-- Records from the left, ending at any point with support at least M. -/
lemma to_record {F : ℕ → ℝ} {s : ℕ → ℤ} {h : ℕ} {M : ℤ}
    (hc : Chords F h) (hm : Majorizes F s h) (hu : ∀ i < h, s i ≤ M)
    (a b : ℕ) (hab : a ≤ b) (hbh : b ≤ h) (hb : (M : ℝ) ≤ F b) :
    ∑ i ∈ Ico a b, missed s M i ≤ ∑ i ∈ Ico a b, gain F s i := by
  by_cases he : a = b
  · simp [he]
  have ha := hm a (by omega)
  by_cases ht : s a < M
  · let P (j : ℕ) := a < j ∧ (j=b ∨ s a < s j)
    have hex : ∃ j, P j := ⟨b,by unfold P; omega⟩
    let j := Nat.find hex
    have hj : P j := Nat.find_spec hex
    have hjb : j ≤ b := Nat.find_min' hex (show P b from ⟨by omega, Or.inl rfl⟩)
    have haj : a < j := hj.1
    have hsj : (s a : ℝ) + 1 ≤ F j := by
      rcases hj.2 with h | h
      · rw [h]
        exact le_trans (by exact_mod_cast (show s a + 1 ≤ M by omega)) hb
      · by_cases h' : j=b
        · rw [h']; exact le_trans (by exact_mod_cast (show s a + 1 ≤ M by omega)) hb
        · exact le_trans (by exact_mod_cast (show s a + 1 ≤ s j by omega)) (hm j (by omega)).1
    have low : ∀ i ∈ Ico a j, s i ≤ s a := by
      intro i hi
      have hi' := mem_Ico.mp hi
      by_contra hn
      exact Nat.find_min hex hi'.2 ⟨by
        by_contra h
        have : i = a := by omega
        subst i
        exact hn le_rfl, Or.inr (by omega)⟩
    rw [← sum_Ico_consecutive _ haj.le hjb, ← sum_Ico_consecutive (gain F s) haj.le hjb]
    exact add_le_add (rising hc haj (by omega) ha.1 hsj low)
      (to_record hc hm hu j b hjb hbh hb)
  · have first : missed s M a ≤ gain F s a := by
      rw [missed, ite_eq_right ht, gain]
      linarith [ha.1,ha.2]
    have haj : a+1 ≤ b := by omega
    rw [← sum_Ico_consecutive _ (Nat.le_succ a) haj,
        ← sum_Ico_consecutive (gain F s) (Nat.le_succ a) haj]
    apply add_le_add _ (to_record hc hm hu (a+1) b haj hbh hb)
    simpa using first
termination_by b-a
decreasing_by all_goals omega


/-- The missing-side bound for one signed coordinate. The values of F at
integer heights may be non-integral. Only the layer supports must be integers. -/
theorem missing_sides {F : ℕ → ℝ} {s : ℕ → ℤ} {h : ℕ} {M : ℤ}
    (hc : Chords F h) (hm : Majorizes F s h)
    (hu : ∀ i < h, s i ≤ M) (attains : ∃ i < h, s i = M) :
    ∑ i ∈ range h, missed s M i ≤ ∑ i ∈ range h, gain F s i := by
  obtain ⟨k,hk,ek⟩ := attains
  have ha : (M : ℝ) ≤ F k := by rw [← ek]; exact (hm k hk).1
  have left := to_record hc hm hu 0 k (by omega) hk.le ha
  let G := fun i => F (h-i)
  let t := fun i => s (h-1-i)
  have cg : Chords G h := by
    intro i j k l hik hkj hil hlj hjh he
    unfold G
    rw [add_comm (F (h-i))]
    exact hc (h-j) (h-i) (h-k) (h-l) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have mg : Majorizes G t h := by
    intro i hi
    have h0 := hm (h-1-i) (by omega)
    unfold G t
    rw [show h-i=h-1-i+1 by omega, show h-(i+1)=h-1-i by omega]
    exact ⟨h0.2,h0.1⟩
  have ug : ∀ i < h, t i ≤ M := fun i _ => hu (h-1-i) (by omega)
  have right := to_record cg mg ug 0 (h-k) (by omega) (by omega)
    (show (M : ℝ) ≤ G (h-k) by unfold G; rw [show h-(h-k)=k by omega]; exact ha)
  have rev (f : ℕ → ℝ) :
      ∑ i ∈ Ico 0 (h-k), f (h-1-i) = ∑ i ∈ Ico k h, f i := by
    rw [sum_Ico_reflect f 0 (show h-k ≤ h-1+1 by omega)]
    rw [show h-1+1-(h-k)=k by omega, show h-1+1-0=h by omega]
  have eq1 : ∑ i ∈ Ico 0 (h-k), missed t M i = ∑ i ∈ Ico k h, missed s M i :=
    rev (missed s M)
  have eq2 : ∑ i ∈ Ico 0 (h-k), gain G t i = ∑ i ∈ Ico k h, gain F s i := by
    rw [← rev]
    apply sum_congr rfl
    intro i hi
    have := mem_Ico.mp hi
    unfold gain G t
    rw [show h-i=h-1-i+1 by omega, show h-(i+1)=h-1-i by omega, add_comm]
  rw [eq1,eq2] at right
  have hsum := add_le_add left right
  rw [sum_Ico_consecutive _ (by omega) hk.le, sum_Ico_consecutive _ (by omega) hk.le] at hsum
  simpa using hsum


/-- A finite-height proof of the variation estimate in Lemma 2.
All interfaces are internal. -/
theorem side_variation {F : ℕ → ℝ} {s : ℕ → ℤ} {h : ℕ}
    (hm : Majorizes F s (h+1)) :
    ∑ i ∈ range h, |(s (i+1) : ℝ) - s i| ≤ ∑ i ∈ range (h+1), gain F s i := by
  have step : ∑ i ∈ range h, |(s (i+1) : ℝ) - s i| ≤
      ∑ i ∈ range h, (gain F s i + (F (i+1) - s (i+1)) - (F i - s i)) := by
    apply sum_le_sum
    intro i hi
    have h' := mem_range.mp hi
    have ha := (hm i (by omega)).2
    have hb := (hm (i+1) (by omega)).1
    unfold gain
    rw [abs_le]
    constructor <;> linarith
  have tel : ∑ i ∈ range h, (gain F s i + (F (i+1) - s (i+1)) - (F i - s i)) =
      (∑ i ∈ range h, gain F s i) + ((F h - s h) - (F 0 - s 0)) := by
    have tt := sum_range_sub (fun i => F i - (s i : ℝ)) h
    simp only [sum_sub_distrib] at tt
    simp only [sum_sub_distrib, sum_add_distrib]
    linarith
  rw [tel] at step
  rw [sum_range_succ]
  have high := (hm h (by omega)).2
  have low := (hm 0 (by omega)).1
  unfold gain at *
  linarith


/-! ## Cardinality and budget arguments -/

/-- An unfilled list of h layers pays at least h units of defect plus
missed sides. Here p is the sum of the two charges in each layer. -/
theorem full_layer {p : ℕ → ℕ} {h m : ℕ} (hc : 3 * ∑ i ∈ range h, p i ≤ m)
    (hh : m < 3*h) : ∃ i < h, p i = 0 := by
  by_contra! hn
  have hle : (∑ _i ∈ range h, (1 : ℕ)) ≤ ∑ i ∈ range h, p i := by
    apply sum_le_sum
    intro i hi
    have := hn i (mem_range.mp hi)
    omega
  simp at hle
  omega

/-- The endpoint terms and total variation imply the nine-cell bound.
w is the sum of coordinate width losses, D the sum of endpoint defects,
u the sum of doubled core area losses and L the total missing count
at the two tips. -/
theorem tip_budget {w D u L E J m : ℕ}
    (hvol : 3*D+3*E+J ≤ m) (hw : w ≤ E) (hu : u ≤ J)
    (he : 2*L=2*w+u+D) (hm : m ≤ 19) : L+D ≤ 9 := by omega

/-- Pigeonhole step for compressing a coordinate with r missing indices.
The cardinality conclusion supplies two different full planes. -/
theorem two_planes {b : ℕ} (bad : Finset ℕ) (hb : 10 < b) (hc : bad.card ≤ 9) :
    2 ≤ ((range b) \ bad).card := by
  have h := card_le_card (show bad ∩ range b ⊆ bad from inter_subset_left)
  rw [card_sdiff,card_range]
  omega

/-! ## Arithmetic classifiers and the cap table -/

/-- Three factors in sorted order, with a prescribed lower bound on the middle. -/
def Triple (u t : ℕ) : Prop :=
  ∃ a b h : ℕ, 2 ≤ a ∧ a ≤ b ∧ b ≤ h ∧ u ≤ b ∧ t = a*b*h

/-- A fixed first factor and two further factors, each at least u. -/
def Fixed (a u t : ℕ) : Prop :=
  ∃ b h : ℕ, u ≤ b ∧ b ≤ h ∧ t = a*b*h

def C14 (n : ℕ) : Prop :=
  Triple 3 (n+3) ∨ Fixed 2 2 (n+4) ∨ Fixed 3 2 (n+4) ∨
  n%4=3 ∨ n%9=4 ∨ n%6=5
def C16 (n : ℕ) : Prop :=
  Triple 2 (n+3) ∨ Triple 2 (n+4) ∨ Fixed 2 3 (n+5) ∨ n%4=2
def C17 (n : ℕ) : Prop :=
  n%12 ≠ 10 ∨ n%10=4 ∨ Triple 2 (n+3) ∨ Fixed 2 2 (n+4) ∨ Fixed 3 2 (n+5)
def C19 (n : ℕ) : Prop :=
  n%12 ≠ 9 ∨ n%10=3 ∨ n%9=3 ∨ Triple 2 (n+4) ∨ Fixed 2 2 (n+5)

/-- The four columns of the table use the original base dimensions.
Their tests are invariant under truncation at ten. -/
def Row14 (a b s : ℕ) : Prop :=
  (s=3 ∧ 3 ≤ b) ∨ (s=4 ∧ a ≤ 3) ∨
  (s=5 ∧ ((a=2 ∧ b=2) ∨ (a=2 ∧ b=4) ∨ (a=3 ∧ b=3))) ∨
  (s=7 ∧ a=2 ∧ b=3)
def Row16 (a b s : ℕ) : Prop :=
  s=3 ∨ s=4 ∨ (s=5 ∧ a=2 ∧ 3 ≤ b) ∨ (s=6 ∧ a=2 ∧ (b=2 ∨ b=4))
def Row17 (a b s : ℕ) : Prop :=
  s=3 ∨ (s=4 ∧ a=2) ∨ (s=5 ∧ a ≤ 4) ∨
  (s=6 ∧ ((a=2 ∧ b=3) ∨ (a=2 ∧ b=5) ∨ (a=3 ∧ b=4))) ∨
  (s=7 ∧ a=2 ∧ 3 ≤ b) ∨ (s=8 ∧ a=2 ∧ b=4)
def Row19 (a b s : ℕ) : Prop :=
  (s=4 ∧ 3 ≤ b) ∨ (s=5 ∧ a ≤ 3) ∨
  (s=6 ∧ ((a=2 ∧ b ≤ 4) ∨ (a=3 ∧ b=3))) ∨
  (s=7 ∧ ((a=2 ∧ b=3) ∨ (a=2 ∧ b=5) ∨ (a=3 ∧ b=3))) ∨
  (s=8 ∧ a=2 ∧ b=3) ∨ (s=9 ∧ a=2 ∧ b=4)

theorem truncate (a b s : ℕ) :
    (Row14 (min a 10) (min b 10) s ↔ Row14 a b s) ∧
    (Row16 (min a 10) (min b 10) s ↔ Row16 a b s) ∧
    (Row17 (min a 10) (min b 10) s ↔ Row17 a b s) ∧
    (Row19 (min a 10) (min b 10) s ↔ Row19 a b s) := by
  unfold Row14 Row16 Row17 Row19
  have h2 (v : ℕ) : min v 10 = 2 ↔ v=2 := by omega
  have h3 (v : ℕ) : min v 10 = 3 ↔ v=3 := by omega
  have h4 (v : ℕ) : min v 10 = 4 ↔ v=4 := by omega
  have h5 (v : ℕ) : min v 10 = 5 ↔ v=5 := by omega
  have g3 (v : ℕ) : 3 ≤ min v 10 ↔ 3 ≤ v := by omega
  have l3 (v : ℕ) : min v 10 ≤ 3 ↔ v ≤ 3 := by omega
  have l4 (v : ℕ) : min v 10 ≤ 4 ↔ v ≤ 4 := by omega
  simp only [h2,h3,h4,h5,g3,l3,l4,iff_self, and_self]

theorem cap14 {n a b h s : ℕ} (ha : 2 ≤ a) (hb : a ≤ b) (hh : b ≤ h)
    (hp : n+s=a*b*h) (hr : Row14 a b s) : C14 n := by
  unfold C14
  rcases hr with ⟨rfl,hl⟩ | ⟨rfl,hu⟩ | ⟨rfl,r⟩ | ⟨rfl,rfl,rfl⟩
  · exact Or.inl ⟨a,b,h,ha,hb,hh,hl,hp⟩
  · interval_cases a
    · exact Or.inr (Or.inl ⟨b,h,hb,hh,hp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b,h,by omega,hh,hp⟩))
  · rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      norm_num at hp <;> right <;> right <;> right <;> omega
  · norm_num at hp
    right; right; right; omega

theorem cap16 {n a b h s : ℕ} (ha : 2 ≤ a) (hb : a ≤ b) (hh : b ≤ h)
    (hp : n+s=a*b*h) (hr : Row16 a b s) : C16 n := by
  unfold C16
  rcases hr with rfl | rfl | ⟨rfl,rfl,hl⟩ | ⟨rfl,rfl,hl⟩
  · exact Or.inl ⟨a,b,h,ha,hb,hh,by omega,hp⟩
  · exact Or.inr (Or.inl ⟨a,b,h,ha,hb,hh,by omega,hp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b,h,hl,hh,hp⟩))
  · right; right; right
    rcases hl with rfl|rfl <;> norm_num at hp <;> omega

theorem cap17 {n a b h s : ℕ} (ha : 2 ≤ a) (hb : a ≤ b) (hh : b ≤ h)
    (hp : n+s=a*b*h) (hr : Row17 a b s) : C17 n := by
  unfold C17
  rcases hr with rfl | ⟨rfl,rfl⟩ | ⟨rfl,hu⟩ | ⟨rfl,r⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨a,b,h,ha,hb,hh,by omega,hp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b,h,hb,hh,hp⟩)))
  · interval_cases a
    · rw [mul_assoc] at hp; left; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b,h,by omega,hh,hp⟩)))
    · rw [mul_assoc] at hp; left; omega
  · rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at hp
    · left; omega
    · right; left; omega
    · left; omega
  · rw [mul_assoc] at hp; left; omega
  · norm_num at hp; left; omega

theorem cap19 {n a b h s : ℕ} (ha : 2 ≤ a) (hb : a ≤ b) (hh : b ≤ h)
    (hp : n+s=a*b*h) (hr : Row19 a b s) : C19 n := by
  unfold C19
  rcases hr with ⟨rfl,_⟩ | ⟨rfl,hu⟩ | ⟨rfl,r⟩ | ⟨rfl,r⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a,b,h,ha,hb,hh,by omega,hp⟩)))
  · interval_cases a
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b,h,hb,hh,hp⟩)))
    · rw [mul_assoc] at hp; left; omega
  · rcases r with ⟨rfl,hb'⟩|⟨rfl,rfl⟩
    · interval_cases b <;> norm_num at hp <;> left <;> omega
    · norm_num at hp; right; right; left; omega
  · rcases r with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at hp
    · left; omega
    · right; left; omega
    · left; omega
  · norm_num at hp; left; omega
  · norm_num at hp; left; omega


/-! ## Arithmetic of the construction templates

A fixed dimension must stay unchanged. A stretchable dimension can
have any value above or equal to its initial length. -/

def At (r x : ℕ) : Prop := x = r
def Grow (r x : ℕ) : Prop := r ≤ x

def Size (f g l : ℕ → Prop) (t : ℕ) : Prop :=
  ∃ a b h : ℕ, f a ∧ g b ∧ l h ∧ t=a*b*h

def Post (a b h t : ℕ) : Prop := Size (At a) (At b) (Grow h) t
def Slab (a b h t : ℕ) : Prop := Size (At a) (Grow b) (Grow h) t
def Free (a b h t : ℕ) : Prop := Size (Grow a) (Grow b) (Grow h) t

lemma post {a b h t z : ℕ} (hz : h ≤ z) (he : t=a*b*z) :
    Post a b h t := ⟨a,b,z,rfl,rfl,hz,he⟩

def Seeds14 (n : ℕ) : Prop :=
  Free 2 3 3 (n+3) ∨ Post 2 2 4 (n+4) ∨ Slab 2 3 3 (n+4) ∨ Slab 3 3 3 (n+4) ∨
  Post 2 2 3 (n+5) ∨ Post 3 3 2 (n+5) ∨ Post 2 3 3 (n+7)
def Seeds16 (n : ℕ) : Prop :=
  Post 2 2 4 (n+4) ∨ Post 2 2 3 (n+6) ∨ Post 2 2 3 (n+3) ∨
  Free 2 3 3 (n+3) ∨ Free 3 3 3 (n+4) ∨ Slab 2 3 3 (n+5)
def Seeds17 (n : ℕ) : Prop :=
  Post 2 2 3 (n+3) ∨ Post 2 2 4 (n+4) ∨ Post 2 2 4 (n+5) ∨
  Slab 2 3 3 (n+4) ∨ Post 2 3 3 (n+6) ∨ Post 2 5 2 (n+6) ∨
  Free 3 3 3 (n+3) ∨ Slab 3 3 3 (n+5)
def Seeds19 (n : ℕ) : Prop :=
  Post 2 2 4 (n+5) ∨ Post 2 2 4 (n+6) ∨ Post 2 3 3 (n+4) ∨
  Post 2 3 3 (n+5) ∨ Post 2 3 3 (n+6) ∨ Post 2 3 3 (n+7) ∨
  Post 2 3 4 (n+8) ∨ Post 3 3 3 (n+6) ∨ Post 2 5 2 (n+7) ∨
  Free 3 3 3 (n+4) ∨ Slab 2 4 3 (n+5)

theorem templates14 {n : ℕ} (hn : 12 ≤ n) (hc : C14 n) : Seeds14 n := by
  unfold Seeds14
  rcases hc with ⟨a,b,h,ha,_,hh,hb,he⟩ | ⟨b,h,hb,hh,he⟩ | ⟨b,h,hb,hh,he⟩ | h | h | h
  · left
    exact ⟨a,b,h,ha,hb,show 3≤h by omega,he⟩
  · right
    by_cases h' : b=2
    · subst b; left; exact post (z:=h) (by omega) he
    right; left
    exact ⟨2,b,h,rfl,show 3≤b by omega,show 3≤h by omega,he⟩
  · right; right
    by_cases h' : b=2
    · subst b; left
      exact ⟨2,3,h,rfl,le_rfl,show 3≤h by omega,he⟩
    right; left
    exact ⟨3,b,h,rfl,show 3≤b by omega,show 3≤h by omega,he⟩
  · right; right; right; right; left
    exact post (z:=(n+5)/4) (by omega) (by omega)
  · right; right; right; right; right; left
    exact post (z:=(n+5)/9) (by omega) (by omega)
  · right; right; right; right; right; right
    exact post (z:=(n+7)/6) (by omega) (by omega)

theorem templates16 {n : ℕ} (hn : 12 ≤ n) (hc : C16 n) : Seeds16 n := by
  unfold Seeds16
  by_cases h0 : n%4=0
  · left; exact post (z:=(n+4)/4) (by omega) (by omega)
  right
  by_cases h2 : n%4=2
  · left; exact post (z:=(n+6)/4) (by omega) (by omega)
  right
  rcases hc with ⟨a,b,h,ha,hb,hh,_,he⟩ | ⟨a,b,h,ha,hb,hh,_,he⟩ | ⟨b,h,hb,hh,he⟩ | h
  · by_cases h' : b=2
    · have : a=2 := by omega
      subst b; subst a
      left; exact post (z:=h) (by omega) he
    right; left
    exact ⟨a,b,h,ha,show 3≤b by omega,show 3≤h by omega,he⟩
  · have ha' : 3 ≤ a := by
      by_contra h'
      rw [show a=2 by omega,mul_assoc] at he
      omega
    right; right; left
    exact ⟨a,b,h,ha',show 3≤b by omega,show 3≤h by omega,he⟩
  · right; right; right
    exact ⟨2,b,h,rfl,hb,show 3≤h by omega,he⟩
  · omega

theorem templates17 {n : ℕ} (hn : 12 ≤ n) (hc : C17 n) : Seeds17 n := by
  unfold Seeds17
  by_cases h1 : n%4=1
  · left; exact post (z:=(n+3)/4) (by omega) (by omega)
  right
  by_cases h0 : n%4=0
  · left; exact post (z:=(n+4)/4) (by omega) (by omega)
  right
  by_cases h3 : n%4=3
  · left; exact post (z:=(n+5)/4) (by omega) (by omega)
  right
  by_cases hn2 : n%6=2
  · left
    exact ⟨2,3,(n+4)/6,rfl,le_rfl,show 3 ≤ (n+4)/6 by omega,by omega⟩
  by_cases hn0 : n%6=0
  · right; left; exact post (z:=(n+6)/6) (by omega) (by omega)
  have hm : n%12=10 := by omega
  rcases hc with h | h | ⟨a,b,h,ha,hb,hh,_,he⟩ | ⟨b,h,hb,hh,he⟩ | ⟨b,h,hb,hh,he⟩
  · contradiction
  · right; right; left; exact post (z:=(n+6)/10) (by omega) (by omega)
  · have ha' : 3 ≤ a := by
      by_contra h'
      rw [show a=2 by omega,mul_assoc] at he
      omega
    right; right; right; left
    exact ⟨a,b,h,ha',show 3≤b by omega,show 3≤h by omega,he⟩
  · have hb' : 3 ≤ b := by
      by_contra h'
      rw [show b=2 by omega] at he
      omega
    left
    exact ⟨2,b,h,rfl,hb',show 3≤h by omega,he⟩
  · have hb' : 3 ≤ b := by
      by_contra h'
      rw [show b=2 by omega] at he
      omega
    right; right; right; right
    exact ⟨3,b,h,rfl,hb',show 3≤h by omega,he⟩

theorem templates19 {n : ℕ} (hn : 12 ≤ n) (hc : C19 n) : Seeds19 n := by
  unfold Seeds19
  by_cases h3 : n%4=3
  · left; exact post (z:=(n+5)/4) (by omega) (by omega)
  right
  by_cases h2 : n%4=2
  · left; exact post (z:=(n+6)/4) (by omega) (by omega)
  right
  by_cases hf : n%6=2
  · left; exact post (z:=(n+4)/6) (by omega) (by omega)
  right
  by_cases hg : n%6=1
  · left; exact post (z:=(n+5)/6) (by omega) (by omega)
  right
  by_cases he : n%6=0
  · left; exact post (z:=(n+6)/6) (by omega) (by omega)
  right
  by_cases hj : n%6=5
  · left; exact post (z:=(n+7)/6) (by omega) (by omega)
  right
  by_cases hi : n%6=4
  · left; exact post (z:=(n+8)/6) (by omega) (by omega)
  right
  have hm : n%12=9 := by omega
  rcases hc with h | h | h | ⟨a,b,h,ha,hb,hh,_,hp⟩ | ⟨b,h,hb,hh,hp⟩
  · contradiction
  · right; left; exact post (z:=(n+7)/10) (by omega) (by omega)
  · left; exact post (z:=(n+6)/9) (by omega) (by omega)
  · have ha' : 3 ≤ a := by
      by_contra h'
      rw [show a=2 by omega,mul_assoc] at hp
      omega
    right; right; left
    exact ⟨a,b,h,ha',show 3≤b by omega,show 3≤h by omega,hp⟩
  · have hb' : 4 ≤ b := by
      by_contra h'
      interval_cases b <;> omega
    right; right; right
    exact ⟨2,b,h,rfl,hb',show 3≤h by omega,hp⟩


/-! ## Arithmetic certificates for the first omissions -/

lemma small_factors {t a b h : ℕ} (ht : t ≤ 124) (ha : 2 ≤ a)
    (hb : a ≤ b) (hh : b ≤ h) (he : t=a*b*h) : a ≤ 4 ∧ b ≤ 7 := by
  constructor
  · by_contra hn
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 5 ≤ a by omega)
      (show 5 ≤ b by omega)) (show 5 ≤ h by omega)
    omega
  · by_contra hn
    have := Nat.mul_le_mul (Nat.mul_le_mul ha (show 8 ≤ b by omega))
      (show 8 ≤ h by omega)
    omega

lemma small_fixed {t a b h : ℕ} (ht : t ≤ 124) (ha : 2 ≤ a)
    (hh : b ≤ h) (he : t=a*b*h) : b ≤ 7 := by
  by_contra hn
  have := Nat.mul_le_mul (Nat.mul_le_mul ha (show 8 ≤ b by omega))
    (show 8 ≤ h by omega)
  omega

theorem obstruction14 : ¬ C14 18 := by
  rintro (⟨a,b,h,ha,hb,hh,_,he⟩ | ⟨b,h,hb,hh,he⟩ | ⟨b,h,hb,hh,he⟩ | h | h | h)
  · obtain ⟨_,_⟩ := small_factors (by decide) ha hb hh he
    interval_cases a <;> interval_cases b <;> omega
  · have := small_fixed (by decide) (by decide) hh he
    interval_cases b <;> omega
  · have := small_fixed (by decide) (by decide) hh he
    interval_cases b <;> omega
  all_goals omega

theorem obstruction16 : ¬ C16 119 := by
  rintro (⟨a,b,h,ha,hb,hh,_,he⟩ | ⟨a,b,h,ha,hb,hh,_,he⟩ | ⟨b,h,hb,hh,he⟩ | h)
  · obtain ⟨_,_⟩ := small_factors (by decide) ha hb hh he
    interval_cases a <;> interval_cases b <;> omega
  · obtain ⟨_,_⟩ := small_factors (by decide) ha hb hh he
    interval_cases a <;> interval_cases b <;> omega
  · have := small_fixed (by decide) (by decide) hh he
    interval_cases b <;> omega
  · omega

theorem obstruction17 : ¬ C17 82 := by
  rintro (h | h | ⟨a,b,h,ha,hb,hh,_,he⟩ | ⟨b,h,hb,hh,he⟩ | ⟨b,h,hb,hh,he⟩)
  · omega
  · omega
  · obtain ⟨_,_⟩ := small_factors (by decide) ha hb hh he
    interval_cases a <;> interval_cases b <;> omega
  · have := small_fixed (by decide) (by decide) hh he
    interval_cases b <;> omega
  · have := small_fixed (by decide) (by decide) hh he
    interval_cases b <;> omega

theorem obstruction19 : ¬ C19 69 := by
  rintro (h | h | h | ⟨a,b,h,ha,hb,hh,_,he⟩ | ⟨b,h,hb,hh,he⟩)
  · omega
  · omega
  · omega
  · obtain ⟨_,_⟩ := small_factors (by decide) ha hb hh he
    interval_cases a <;> interval_cases b <;> omega
  · have := small_fixed (by decide) (by decide) hh he
    interval_cases b <;> omega

theorem before17 {n : ℕ} (hn : 12 ≤ n) (hu : n < 82) : C17 n := by
  by_cases h : n%12 ≠ 10
  · exact Or.inl h
  have : n=22 ∨ n=34 ∨ n=46 ∨ n=58 ∨ n=70 := by omega
  unfold C17
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨3,3,by decide,by decide,rfl⟩)))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨5,5,by decide,by decide,rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨3,7,by decide,by decide,rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨5,5,by decide,by decide,rfl⟩)))

theorem before19 {n : ℕ} (hn : 12 ≤ n) (hu : n < 69) : C19 n := by
  by_cases h : n%12 ≠ 9
  · exact Or.inl h
  have : n=21 ∨ n=33 ∨ n=45 ∨ n=57 := by omega
  unfold C19
  rcases this with rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨5,5,by decide,by decide,rfl⟩)))
  · exact Or.inr (Or.inr (Or.inl rfl))


/-- The two coordinates are independently directed by the separator. -/
def toward (u p q : ℝ) : Prop := if 0 ≤ u then p ≤ q else q ≤ p

lemma linear_toward {u p q : ℝ} (h : toward u p q) : u*p ≤ u*q := by
  unfold toward at h
  split at h
  · exact mul_le_mul_of_nonneg_left h (by assumption)
  · exact mul_le_mul_of_nonpos_left h (by linarith)

/-- Every point of the corner rectangle beyond a strictly separated
point is absent. Construction of the separator is in the manuscript. -/
theorem corner_excluded {P : ℝ → ℝ → Prop} {u v d x y z w : ℝ}
    (hs : ∀ i j, P i j → u*i + v*j ≤ d) (hout : d < u*x + v*y)
    (hx : toward u x z) (hy : toward v y w) : ¬ P z w := by
  intro h
  exact (not_le_of_gt hout)
    (le_trans (add_le_add (linear_toward hx) (linear_toward hy)) (hs z w h))

theorem no_cap_69 {a b h s : ℕ} (ha : 2 ≤ a) (hb : a ≤ b)
    (hh : b ≤ h) (hp : 69+s=a*b*h) : ¬ Row19 (min a 10) (min b 10) s :=
  fun hr => obstruction19 (cap19 ha hb hh hp ((truncate a b s).2.2.2.mp hr))

theorem no_cap_82 {a b h s : ℕ} (ha : 2 ≤ a) (hb : a ≤ b)
    (hh : b ≤ h) (hp : 82+s=a*b*h) : ¬ Row17 (min a 10) (min b 10) s :=
  fun hr => obstruction17 (cap17 ha hb hh hp ((truncate a b s).2.2.1.mp hr))


/-- If a 69-cell stack has no full layer, its arithmetic forces five
levels with charge one, and an adjacent pair of different sizes.
The low-J size bound is supplied by the mixed area argument. -/
theorem uneven_stack {h k p J : ℕ} (c : ℕ → ℕ)
    (hsize : 69 + k = ∑ i ∈ range h, c i)
    (height : 5 ≤ h) (hp : h ≤ p)
    (cost : 6*k + 3*p + J ≤ 19)
    (flat : J ≤ 1 → 69+k ≤ h*h) :
    k = 0 ∧ h = 5 ∧ p = 5 ∧ J ≤ 4 ∧ ∃ i, i+1 < h ∧ c i ≠ c (i+1) := by
  have hs : J ≥ 2 := by
    by_contra hn
    have hf := flat (by omega)
    have := Nat.mul_le_mul (show h ≤ 6 by omega) (show h ≤ 6 by omega)
    omega
  have hk : k = 0 := by omega
  have hh : h = 5 := by omega
  refine ⟨hk,hh,by omega,by omega,?_⟩
  by_contra! bad
  have eq (i : ℕ) (hi : i < h) : c i = c 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (bad i hi).symm.trans (ih (by omega))
  have eqsum : ∑ i ∈ range h, c i = h*c 0 := by
    calc
      _ = ∑ _i ∈ range h, c 0 := sum_congr rfl fun i hi => eq i (mem_range.mp hi)
      _ = _ := by simp
  rw [eqsum,hh] at hsize
  omega

/-- At area difference at least three a positive-area small core
of doubled area at least two has mixed gain at least two. -/
theorem mixed_gain {u v g : ℕ} (hu : 2 ≤ u) (hv : u + 3 ≤ v)
    (hmix : u*v ≤ (u+g)^2) : 2 ≤ g := by
  by_contra h
  have h' : g ≤ 1 := by omega
  have h₁ := Nat.mul_le_mul_left u hv
  have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_left h' u) 2
  nlinarith

/-- An unequal adjacent pair of charge-one layers has one of these
three lower bounds, from the geometric analysis. -/
theorem uneven_cost {J : ℕ} (hc :
    (∃ u v g : ℕ, 2 ≤ u ∧ u+3 ≤ v ∧ u*v ≤ (u+g)^2 ∧ v-u+g ≤ J) ∨
    (∃ delta g : ℕ, 3 ≤ delta ∧ 2 ≤ g ∧ delta+g ≤ J) ∨
    (∃ l r g : ℕ, 2 ≤ l ∧ 2 ≤ r ∧ 1 ≤ g ∧ l+r+g ≤ J)) :
    5 ≤ J := by
  rcases hc with ⟨u,v,g,hu,hv,hmix,hj⟩ | ⟨d,g,hd,hg,hj⟩ | ⟨l,r,g,hl,hr,hg,hj⟩
  · have := mixed_gain hu hv hmix
    omega
  all_goals omega

end SmallSpectrum
