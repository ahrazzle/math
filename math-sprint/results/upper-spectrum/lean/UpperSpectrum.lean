module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Find

/-!
# Integer parameters for the upper volume spectrum

This file proves the arithmetic coverage by the three explicit families in
the manuscript. Statements about the geometric hulls are outside this file.
-/

@[expose] public section
namespace UpperSpectrum

/-- Allowed losses at one triple of arm lengths. -/
def Gap (a b c d : ℤ) : Prop :=
  d = 0 ∨
  (∃ x y z : ℤ, 1 ≤ x ∧ x < a ∧ 1 ≤ y ∧ y < b ∧ 1 ≤ z ∧ z < c ∧
      d = x*y*z ∧ x*y*z ≤ (a-x)*(b-y)*(c-z)) ∨
  (∃ k t : ℤ, 0 ≤ k ∧ a*k ≤ (a-1)*(c-1) ∧ 0 ≤ t ∧ t ≤ b ∧
      d = k*(b+3) + t + 3)

/-- T is the shifted target m + 9(n+2). -/
def HasParameters (n T : ℤ) : Prop :=
  ∃ a b c : ℤ, 2 ≤ a ∧ 1 ≤ b ∧ 2 ≤ c ∧ a+b+c = n-1 ∧
    Gap a b c ((a+3)*(b+3)*(c+3)-T)

theorem first_gaps {a b c d : ℤ} (ha : 2 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (hd : 0 ≤ d) (ht : d ≤ b+3) : Gap a b c d := by
  by_cases h : d = 0
  · exact Or.inl h
  by_cases h2 : d ≤ 2
  · right; left
    refine ⟨1,1,d,by omega, by omega,
      by omega, by omega, by omega, by omega, by ring, ?_⟩
    have ab : 2 ≤ (a-1)*(b-1) := by
      nlinarith [Int.mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ b-1 by omega)]
    nlinarith [Int.mul_nonneg (show 0 ≤ (a-1)*(b-1) by omega) (show 0 ≤ c-d-1 by omega)]
  · right; right
    refine ⟨0,d-3, by omega, ?_, by omega, by omega, by ring⟩
    simpa using Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ c-1 by omega)

/-- For each n at least nine and each target in the top interval, exhibit
a balanced triple of lengths together with valid parameters for its gap. -/
theorem top_interval {n d : ℤ} (hn : 9 ≤ n) (hd : 0 ≤ d)
    (hu : d ≤ (n+1)/3 + 3) :
    ∃ a b c : ℤ, 2 ≤ a ∧ a ≤ c ∧ c ≤ b ∧ b ≤ a+1 ∧ a+b+c = n-1 ∧ Gap a b c d := by
  refine ⟨(n-1)/3, (n+1)/3, n/3, by omega, by omega, by omega, by omega, by omega, ?_⟩
  exact first_gaps (by omega) (by omega) (by omega) hd hu

def height (S B a : ℤ) : ℤ := B*((a+3)*(S-a+3))

/-- From two adjacent products, extract the adjustable height and branch. -/
theorem stair_block {a b c T : ℤ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hsq : a+c-1 ≤ a*a)
    (hlo : (b+3)*((a+2)*(c+4)) ≤ T)
    (hhi : T ≤ (a+3)*(b+3)*(c+3))
    (h1 : ¬ (b+3) ∣ T+1) (h2 : ¬ (b+3) ∣ T+2) :
    Gap a b c ((a+3)*(b+3)*(c+3)-T) := by
  let D := (a+3)*(b+3)*(c+3)-T
  by_cases hz : D = 0
  · exact Or.inl hz
  have hd : D ≥ 3 := by
    have dne1 : D ≠ 1 := by
      intro he
      exact h1 ⟨(a+3)*(c+3), by unfold D at he; linarith⟩
    have dne2 : D ≠ 2 := by
      intro he
      exact h2 ⟨(a+3)*(c+3), by unfold D at he; linarith⟩
    have : D ≥ 0 := sub_nonneg.mpr hhi
    omega
  let k := (D-3)/(b+3)
  let t := (D-3)%(b+3)
  have hk : 0 ≤ k := Int.ediv_nonneg (by omega) (by omega)
  have ht : 0 ≤ t := Int.emod_nonneg _ (by omega)
  have ht' : t < b+3 := Int.emod_lt_of_pos _ (by omega)
  have eq : D = k*(b+3)+t+3 := by
    have hj : t+(b+3)*k = D-3 := Int.emod_add_mul_ediv _ _
    linarith
  have tb : t ≤ b := by
    by_contra hbad
    unfold D at eq
    rcases (show t = b+1 ∨ t = b+2 by omega) with e | e
    · exact h1 ⟨(a+3)*(c+3) - k - 1, by linarith⟩
    · exact h2 ⟨(a+3)*(c+3) - k - 1, by linarith⟩
  have kc : k ≤ c-a := by
    by_contra hbad
    have hp := Int.mul_nonneg (show 0 ≤ k-(c-a+1) by omega) (show 0 ≤ b+3 by omega)
    unfold D at eq
    linarith
  exact Or.inr (Or.inr ⟨k,t,hk,by
    have hp := Int.mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ c-a-k by omega)
    linarith, ht,tb,eq⟩)


/-- A whole band, including the extra two points at its upper end.
The parameter K can be any integer with K² ≥ S−1 in the indicated range. -/
theorem fixed_interval {S B K T : ℤ} (hB : 6 ≤ B) (hK : 3 ≤ K)
    (hfit : K ≤ S/2) (hs : S-1 ≤ K*K)
    (hlo : B*(K+2)*(S-K+4) ≤ T)
    (hhi : T ≤ height S B (S/2))
    (hgood : (¬ B ∣ T+1) ∧ (¬ B ∣ T+2) ∨ height S B (S/2)-T ≤ 2) :
    HasParameters (S+B-2) T := by
  rcases hgood with ⟨h1,h2⟩ | ht
  · let P := fun j : ℕ => K ≤ (j:ℤ) ∧ T ≤ height S B j
    have hex : ∃ j, P j := by
      use (S/2).toNat
      unfold P
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ S/2)]
      exact ⟨hfit,hhi⟩
    let a : ℤ := Nat.find hex
    have ha : K ≤ a ∧ T ≤ height S B a := Nat.find_spec hex
    have hu : a ≤ S/2 := by
      have h : P (S/2).toNat := by
        unfold P
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ S/2)]
        exact ⟨hfit,hhi⟩
      have hle := Nat.find_min' hex h
      unfold a
      omega
    have hlow : height S B (a-1) ≤ T := by
      by_cases h : a = K
      · rw [h]
        unfold height
        linarith
      by_contra hn
      have h : P (a-1).toNat := by
        unfold P
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ a-1)]
        exact ⟨by omega, by omega⟩
      have hle := Nat.find_min' hex h
      unfold a at ha hle
      omega
    refine ⟨a,B-3,S-a,by omega,by omega,by omega,by omega,?_⟩
    have hn : B-3+3 = B := by ring
    apply stair_block (by omega) (by omega)
    · nlinarith [Int.mul_nonneg (show 0 ≤ a-K by omega) (show 0 ≤ a+K by omega)]
    · unfold height at hlow
      linarith
    · have hh := ha.2
      unfold height at hh
      linarith
    · rw [hn]; exact h1
    · rw [hn]; exact h2
  · refine ⟨S/2,B-3,S-S/2,by omega,by omega,by omega,by omega,?_⟩
    unfold height at hhi ht
    apply first_gaps (by omega) (by omega) (by omega) <;> linarith

end UpperSpectrum
