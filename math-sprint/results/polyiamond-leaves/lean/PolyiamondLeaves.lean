module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Leaf excess and sharpness from the geometric inequalities of Kurz. -/
@[expose] public section
namespace PolyiamondLeaves

abbrev Axis := Fin 3
private theorem tri : ∀ i : Axis, i=0 ∨ i=1 ∨ i=2 := by decide
abbrev Row := Axis → ℕ
def count (r : Row) : ℤ := (r 0 : ℤ) + r 1 + r 2

/-- Twice the sum in the lower bound of Proposition L5, omitting the N terms. -/
def fee (a : ℕ) : ℤ := ((a-1 : ℕ) : ℤ) * ((a-2 : ℕ) : ℤ)
def bill (r : Row) := fee (r 0) + fee (r 1) + fee (r 2)

theorem fee_bounds (m : ℕ) :
    0 ≤ fee m ∧ 2*(m:ℤ)-4 ≤ fee m ∧ 4*(m:ℤ)-10 ≤ fee m := by
  unfold fee
  by_cases h : 2 ≤ m
  · rw [Int.ofNat_sub (by omega : 1 ≤ m), Int.ofNat_sub h]
    push_cast
    have f : 0 ≤ ((m : ℤ)-3)*((m : ℤ)-4) := by
      rcases le_or_gt (m:ℤ) 3 with a|a
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have g : 0 ≤ ((m : ℤ)-2)*((m : ℤ)-3) := by
      rcases le_or_gt (m:ℤ) 2 with a|a
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    exact ⟨mul_nonneg (by omega) (by omega), by linarith, by linarith⟩
  · rw [show m-1=0 by omega]
    simp
    omega

theorem row_bounds (r : Row) (D : ℤ) (h : bill r ≤ 2*D) :
    0 ≤ D ∧ count r ≤ D+6 ∧
    ∀ i : Axis, (r i : ℤ) ≤ D+2 ∧ 2*(r i : ℤ) ≤ D+5 := by
  have a := fee_bounds (r 0)
  have b := fee_bounds (r 1)
  have c := fee_bounds (r 2)
  unfold bill at h
  unfold count
  refine ⟨by omega, by omega, ?_⟩
  intro i
  have hi : i=0 ∨ i=1 ∨ i=2 := tri i
  rcases hi with h'|h'|h' <;> subst i <;> omega

/-- A repeated type rules out all opposite-color leaves of other axes. -/
def Excludes (r s : Row) := ∀ i j, i ≠ j → 2 ≤ r i → s j = 0

theorem concentrated {r s : Row} {D : ℤ}
    (u : Excludes r s) (v : Excludes s r)
    (hr : bill r ≤ 2*D) (hs : bill s ≤ 2*D)
    (i : Axis) (hi : 2 ≤ r i) : count r + count s ≤ D+6 := by
  obtain ⟨_,hr',ar⟩ := row_bounds r D hr
  obtain ⟨_,_,as'⟩ := row_bounds s D hs
  have e : ∀ j, i ≠ j → s j = 0 := fun j h => u i j h hi
  have f : count s = (s i : ℤ) := by
    unfold count
    have a := e 0
    have b := e 1
    have c := e 2
    have h : i=0 ∨ i=1 ∨ i=2 := tri i
    rcases h with t|t|t <;> subst i <;> simp at a b c <;> omega
  have a := ar i
  have b := as' i
  by_cases h : s i = 0
  · omega
  have p : ∀ j, i ≠ j → r j ≤ 1 := by
    intro j hj
    by_contra hn
    exact h (u j i (Ne.symm hj) (by omega))
  have p0 := p 0
  have p1 := p 1
  have p2 := p 2
  have v0 := v i 0
  have v1 := v i 1
  have v2 := v i 2
  have t : i=0 ∨ i=1 ∨ i=2 := tri i
  unfold count at hr' ⊢
  rw [show (s 0:ℤ) + s 1 + s 2 = s i from f]
  rcases t with z|z|z <;> subst i <;> simp at p0 p1 p2 v0 v1 v2 <;> omega

theorem distributions {r s : Row} {D : ℤ}
    (u : Excludes r s) (v : Excludes s r)
    (hr : bill r ≤ 2*D) (hs : bill s ≤ 2*D) : count r + count s ≤ D+6 := by
  by_cases a : ∃ i, 2 ≤ r i
  · obtain ⟨i,h⟩ := a
    exact concentrated u v hr hs i h
  by_cases b : ∃ i, 2 ≤ s i
  · obtain ⟨i,h⟩ := b
    rw [add_comm]
    exact concentrated v u hs hr i h
  have q := (row_bounds r D hr).1
  have ar (i : Axis) : r i ≤ 1 := by by_contra h; exact a ⟨i, by omega⟩
  have bs (i : Axis) : s i ≤ 1 := by by_contra h; exact b ⟨i, by omega⟩
  unfold count
  have := ar 0
  have := ar 1
  have := ar 2
  have := bs 0
  have := bs 1
  have := bs 2
  omega


/-- The inputs required from the individual figures. The last inequality
combines Corollary III with choosing a lower apex for a repeated type. -/
structure Data (X : Type) where
  size : X → ℕ
  gap : X → ℤ
  row : X → Bool → Row
  b : X → Axis → ℤ
  d : X → Bool → ℤ
  classicalBound : ∀ x c, bill (row x c) ≤ 2 * gap x
  budget : ∀ x c i j, i ≠ j → b x i + b x j ≤ d x c + d x (!c)
  erase : ∀ x c i, 7 ≤ count (row x true) + count (row x false) →
    0 < row x c i → ∃ y, size y < size x ∧
      count (row x true) + count (row x false) ≤
        count (row y true) + count (row y false) + 1 ∧
      gap y + d x c - b x i + (if 2 ≤ row x c i then 1 else 0) ≤ gap x

variable {X : Type} (G : Data X)
def Data.leaves (B : Data X) (x : X) := count (B.row x true) + count (B.row x false)

theorem leaf_excess (x : X) : G.leaves x ≤ G.gap x + 6 := by
  suffices h : ∀ n : ℕ, ∀ t : X, G.size t = n → G.leaves t ≤ G.gap t + 6 from
    h (G.size x) x rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t ht
    by_contra bad
    have nonneg := (row_bounds _ _ (G.classicalBound t true)).1
    have many : 7 ≤ G.leaves t := by omega
    have necessary (c : Bool) (i : Axis) (hi : 0 < G.row t c i) :
        G.d t c + (if 2 ≤ G.row t c i then 1 else 0) ≤ G.b t i := by
      obtain ⟨y,hy,hv,hg⟩ := G.erase t c i many hi
      have hy' := ih (G.size y) (by omega) y rfl
      change G.leaves t ≤ G.leaves y + 1 at hv
      omega
    have ex (c : Bool) : Excludes (G.row t c) (G.row t (!c)) := by
      intro i j hn hi
      by_contra hj
      have a := necessary c i (by omega)
      rw [ite_eq_left hi] at a
      have b := necessary (!c) j (by omega)
      have q := G.budget t c i j hn
      split at b <;> omega
    exact bad (distributions (ex true) (ex false) (G.classicalBound t true)
      (G.classicalBound t false))


/-- W is the intermediate support bound of Lemma 8.5. B is the area
after deleting the selected leaf. z records a support increment. -/
theorem apex_bound {m z A B Ψ W W' R : ℤ}
    (hm : m = 1 ∨ m = 2) (hz : 0 ≤ z)
    (step : W - W' = R - (m-1))
    (upper : W ≤ Ψ) (lower : B ≤ W')
    (saved : m = 2 → z = 0 → B ≤ W'-1) :
    R - z - (A - B) ≤ Ψ - A := by
  omega

theorem apex_sharp {m z A B Ψ W W' R : ℤ}
    (hm : m = 1 ∨ m = 2) (hz : 0 ≤ z)
    (step : W - W' = R - (m-1))
    (upper : W ≤ Ψ) (lower : B ≤ W')
    (saved : m = 2 → z = 0 → B ≤ W'-1)
    (eq : Ψ = A) (sharpCorner : 0 ≤ R - z - (A - B)) :
    R - z - (A - B) = 0 := by
  have h := apex_bound (A := A) hm hz step upper lower saved
  omega

end PolyiamondLeaves
