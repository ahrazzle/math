module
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
# A missing polycube volume

The first part proves the width estimate for the support samples in one
signed coordinate. This proof only uses discrete concavity. The integration
between integer heights and the geometric application are in the manuscript.
-/

@[expose] public section
namespace MissingVolume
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

/-! ## Integer restrictions in Sections 5–8 -/

/-- Six times the loss from one end of a full 2×2 prism. A zero is at
one corner and a is at the opposite corner. -/
def endLoss (a b c : ℕ) : ℕ :=
  a+b+c + min a (b+c) + 3*(min a b + min a c)

/-- Possible sums in the six rows of the end table. -/
def endRow (s L : ℕ) : Prop :=
  (s = 0 ∧ L = 0) ∨ (s = 1 ∧ L = 1) ∨
  (s = 2 ∧ (L = 2 ∨ L = 6)) ∨
  (s = 3 ∧ (L = 3 ∨ L = 7 ∨ L = 10)) ∨
  (s = 4 ∧ (L = 4 ∨ L = 8 ∨ L = 11 ∨ L = 12)) ∨
  (s = 5 ∧ (L = 5 ∨ L = 9 ∨ L = 12 ∨ L = 13 ∨ L = 16))

lemma end_table {a b c : ℕ} (hs : a+b+c ≤ 5) : endRow (a+b+c) (endLoss a b c) := by
  unfold endRow endLoss
  simp only [min_def]
  have hb : a ≤ 5 := by omega
  split_ifs <;> first | omega | (interval_cases a <;> omega)

/-- Internal missing cells are allowed. Their count is the difference
between five and the sum of the two triples. -/
theorem five_missing {a b c d e f : ℕ} (hs : a+b+c+(d+e+f) ≤ 5) :
    endLoss a b c + endLoss d e f ≠ 14 := by
  have ht := end_table (a:=a) (b:=b) (c:=c) (by omega)
  have hb := end_table (a:=d) (b:=e) (c:=f) (by omega)
  unfold endRow at ht hb
  omega

/-- The three displayed fractions in Theorem 1 must all be prime integers. -/
def Exceptional (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    n+3 = 2*p ∧ n+5 = 4*q ∧ n+4 = 3*r

/-- Parameters for exactly the five box constructions of Section 9.
The third case uses side lengths 2, a and b. -/
def Parameters (n : ℕ) : Prop :=
  (∃ h : ℕ, 4 ≤ h ∧ n+4 = 4*h) ∨
  (∃ h : ℕ, 5 ≤ h ∧ n+6 = 4*h) ∨
  (∃ a b : ℕ, 2 ≤ a ∧ 3 ≤ b ∧ n+3 = 2*(a*b)) ∨
  (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ n+5 = 2*(a*b)) ∨
  (∃ a b : ℕ, 3 ≤ a ∧ 3 ≤ b ∧ n+4 = 3*(a*b))

lemma avoid_small {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hlt : k < p) :
    ¬ k ∣ p := by
  intro he
  have := hp.eq_one_or_self_of_dvd k he
  omega

lemma residue {p q n : ℕ} (hn : 12 ≤ n)
    (hp : p.Prime) (hq : q.Prime) (ep : n+3=2*p) (eq : n+5=4*q) :
    n % 24 = 23 := by
  have h1 := avoid_small (k:=2) hq (by decide) (by omega)
  have h2 := avoid_small (k:=3) hq (by decide) (by omega)
  have h3 := avoid_small (k:=3) hp (by decide) (by omega)
  have hq1 : q = 3*(q/3) + 1 := by
    have hq2 : q ≠ 3*(q/3)+2 := by
      intro h
      exact h3 ⟨2*(q/3)+1,by omega⟩
    omega
  have hqodd : q/3 = 2*((q/3)/2) := by
    by_contra h
    exact h1 ⟨3*(q/3/2)+2,by omega⟩
  have : n = 24*(q/3/2-1) + 23 := by omega
  rw [this]
  omega

theorem exceptional_bounds {n : ℕ} (hn : 12 ≤ n) (he : Exceptional n) :
    119 ≤ n ∧ n % 24 = 23 := by
  obtain ⟨p,q,r,hp,hq,hr,ep,eq,er⟩ := he
  have hm := residue hn hp hq ep eq
  refine ⟨?_,hm⟩
  have h1 := avoid_small (k:=3) hr (by decide) (by omega)
  have h2 := avoid_small (k:=5) hp (by decide) (by omega)
  have h3 := avoid_small (k:=5) hr (by decide) (by omega)
  have h4 : q ≠ 25 := by intro h; rw [h] at hq; norm_num at hq
  by_contra h
  have hcases : n=23 ∨ n=47 ∨ n=71 ∨ n=95 := by omega
  rcases hcases with h|h|h|h <;> omega

theorem first_exception : Exceptional 119 := by
  refine ⟨61,31,41,?_⟩
  norm_num

lemma factors {n : ℕ} (hn : 6 ≤ n) (hc : ¬n.Prime) :
    ∃ a b : ℕ, 2 ≤ a ∧ 3 ≤ b ∧ n = a*b := by
  obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hc
  have ha' : 2 ≤ a := by
    by_contra h
    interval_cases a <;> simp at he <;> omega
  have hb' : 2 ≤ b := by
    by_contra h
    interval_cases b <;> simp at he <;> omega
  by_cases h : 3 ≤ b
  · exact ⟨a,b,ha',h,he.symm⟩
  have : b = 2 := by omega
  rw [this] at he
  exact ⟨b,a,hb',by omega,by rw [mul_comm, this, he]⟩

lemma get_parameters {n : ℕ} (hn : 12 ≤ n) (hne : ¬ Exceptional n) :
    Parameters n := by
  by_cases h0 : n % 4 = 0
  · exact Or.inl ⟨(n+4)/4,by omega,by omega⟩
  by_cases h2 : n % 4 = 2
  · exact Or.inr (Or.inl ⟨(n+6)/4,by omega,by omega⟩)
  let p := (n+3)/2
  have ep : n+3=2*p := by unfold p; omega
  refine Or.inr (Or.inr ?_)
  by_cases hp : p.Prime
  · have hp2 := avoid_small (k:=2) hp (by decide) (by omega)
    let q := (n+5)/4
    have eq : n+5=4*q := by unfold q; omega
    have hq6 : 6 ≤ q := by
      by_contra h
      have : p=9 := by omega
      rw [this] at hp
      norm_num at hp
    right
    by_cases hq : q.Prime
    · have hm := residue hn hp hq ep eq
      let r := (n+4)/3
      have er : n+4=3*r := by unfold r; omega
      have hr : ¬ r.Prime := fun hr => hne ⟨p,q,r,hp,hq,hr,ep,eq,er⟩
      obtain ⟨a,b,ha,hb,hab⟩ := factors (by omega) hr
      have ha' : 3 ≤ a := by
        by_contra h
        rw [show a=2 by omega] at hab
        omega
      exact Or.inr ⟨a,b,ha',hb,by omega⟩
    · obtain ⟨a,b,ha,hb,hab⟩ := factors hq6 hq
      exact Or.inl ⟨2*a,b,by omega,hb,by rw [mul_assoc 2 a b]; omega⟩
  · obtain ⟨a,b,ha,hb,hab⟩ := factors (by omega) hp
    exact Or.inl ⟨a,b,ha,hb,by omega⟩

lemma prime_product {p a b : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (he : p=a*b) : False := by
  have h := hp.eq_one_or_self_of_dvd a ⟨b,he⟩
  rcases h with h | h
  · omega
  · nlinarith

lemma twice_prime {p a b : ℕ} (hp : p.Prime) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (he : 2*p=a*b) : False := by
  have h : p ∣ a*b := by rw [← he]; exact Nat.dvd_mul_left p 2
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by omega) h
    nlinarith
  · have := Nat.le_of_dvd (by omega) h
    nlinarith

/-- The exact arithmetic dichotomy. Geometric realizability for each
family and the converse geometric reduction are manuscript results. -/
theorem parameter_iff {n : ℕ} (hn : 12 ≤ n) : Parameters n ↔ ¬ Exceptional n := by
  refine ⟨?_,get_parameters hn⟩
  rintro h ⟨p,q,r,hp,hq,hr,ep,eq,er⟩
  rcases h with ⟨h,_,hh⟩ | ⟨h,_,hh⟩ | ⟨a,b,ha,hb,he⟩ | ⟨a,b,ha,hb,he⟩ | ⟨a,b,ha,hb,he⟩
  · omega
  · omega
  · exact prime_product hp ha (by omega : 2 ≤ b) (by omega)
  · exact twice_prime hq ha hb (by omega)
  · exact prime_product hr (by omega : 2 ≤ a) (by omega : 2 ≤ b) (by omega)


/-- A full box cannot have either of the two semiprime volumes. -/
theorem no_three_factors {n a b h : ℕ} (he : Exceptional n)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hh : 2 ≤ h) :
    a*b*h ≠ n+3 ∧ a*b*h ≠ n+4 := by
  obtain ⟨p,q,r,hp,_,hr,ep,_,er⟩ := he
  have rule {x d : ℕ} (hx : x.Prime) (hd : d ≤ 3) (prod : a*b*h = d*x) : False := by
    have div : x ∣ (a*b)*h := prod.symm ▸ Nat.dvd_mul_left x d
    have low : 4 ≤ a*b := by nlinarith
    have more : 4*x ≤ (a*b)*h := by
      rcases hx.dvd_mul.mp div with h'|h'
      · have : 2*x ≤ a*b := by
          rcases hx.dvd_mul.mp h' with h''|h''
          · have := Nat.le_of_dvd (by omega) h''
            nlinarith
          · have := Nat.le_of_dvd (by omega) h''
            nlinarith
        nlinarith
      · have := Nat.le_of_dvd (by omega) h'
        nlinarith
    nlinarith [hx.two_le]
  exact ⟨fun e => rule hp (by decide : 2 ≤ 3) (e.trans ep),
    fun e => rule hr (by decide : 3 ≤ 3) (e.trans er)⟩

/-- In the one-constant-width case, the difference of core areas
is at least six even after subtracting every corner loss. -/
theorem constant_width {a k T n : ℕ} (hn : 12 ≤ n) (he : Exceptional n)
    (ha : 2 ≤ a) (hk : 2 ≤ k) (ht : T = 2 ∨ T = 3) (hdeep : T = 3 → 3 ≤ a)
    (hprod : n+T = a*k) : 6 + (2*T-2) ≤ 2*(a-1) := by
  have hb := exceptional_bounds hn he
  obtain ⟨p,q,r,hp,_,_,ep,_,_⟩ := he
  rcases ht with h|h
  · by_contra h'
    have hu : a ≤ 4 := by omega
    interval_cases a <;> omega
  · by_cases hl : 3 ≤ k
    · exact False.elim (twice_prime hp (hdeep h) hl (by omega))
    · rw [show k=2 by omega] at hprod
      omega

/-- For defect two, after the width and area comparisons the same-end
case forces the 2×2×q box. -/
theorem same_end {a b h T q : ℤ} (hq : 31 ≤ q) (ha : 2 ≤ a) (hab : a ≤ b) (hh : 2 ≤ h)
    (ht : T = 2 ∨ T = 3) (hdeep : T = 3 → 3 ≤ a)
    (hp : 4*q-5+T = a*b*h - a - b + 1)
    (hr : 2*(a+b-3) ≤ 8) (hfull : 10 ≤ h → 2*(a+b-3) ≤ 4) :
    a = 2 ∧ b = 2 ∧ h = q := by
  have hu : a ≤ 3 := by omega
  have hv : 2 ≤ b := by omega
  have hw : b ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at hp <;> omega

theorem opposite_ends {a b h T q : ℤ} (hq : 31 ≤ q) (ha : 2 ≤ a) (hab : a ≤ b) (hh : 2 ≤ h)
    (ht : T = 2 ∨ T = 3) (hdeep : T = 3 → 3 ≤ a)
    (hp : 4*q-5+T = a*b*h - a - b)
    (hr : a+b-4 ≤ 4) (hfull : 8 ≤ h → 2*(b-1)+1 ≤ 4) : False := by
  have hu : a ≤ 4 := by omega
  have hv : 2 ≤ b := by omega
  have hw : b ≤ 6 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at hp <;> omega


/-- Once the two-layer mixed-area argument forces the doubled area difference
to equal one, there are only two residual patterns of corner cuts. -/
theorem two_layers {n a b T rK rH dK dH : ℤ} (hn : n % 2 = 1)
    (ha : 2 ≤ a) (hp : n+T = a*(2*b-1)) (hd : dK+dH=3)
    (hk : 0 ≤ dK) (hh : 0 ≤ dH)
    (hcK : dK ≤ rK ∧ rK ≤ dK*dK) (hcH : dH ≤ rH ∧ rH ≤ dH*dH)
    (hr : 2*T=3+rK+rH) (hu : 2*(a-1)+rK-rH=1) :
    rK=1 ∧ dK=1 ∧ dH=2 ∧ ((a=2 ∧ rH=2) ∨ (a=3 ∧ rH=4)) := by
  have hne : rK ≠ 0 := by
    intro h
    have ht : T=a := by omega
    have : n=2*(a*(b-1)) := by nlinarith
    omega
  have hl : dK ≤ 3 := by omega
  interval_cases dK
  · omega
  · have : dH = 2 := by omega
    rw [this] at hcH
    omega
  · have : dH = 1 := by omega
    rw [this] at hcH
    omega
  · have : dH = 0 := by omega
    rw [this] at hcH
    omega

end MissingVolume
