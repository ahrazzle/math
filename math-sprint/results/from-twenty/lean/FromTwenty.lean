module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.Basic

@[expose] public section
namespace FromTwenty

/-- The first three gaps are arms or cyclic paths. Larger gaps are staircase blocks. -/
def Block (q B g : ℤ) : Prop :=
  (0 ≤ g ∧ g ≤ 2) ∨
  ∃ k t : ℤ, 0 ≤ k ∧ k ≤ q+1 ∧ 0 ≤ t ∧ t ≤ B-3 ∧ g=k*B+t+3

lemma accepted {q B l r g : ℤ} (hb : 3 ≤ B) (hl : 0 ≤ l) (hk : l ≤ q+1)
    (hr : 0 ≤ r) (hu : r < B) (h : l=0 ∨ r=0 ∨ 3 ≤ r)
    (he : g=l*B+r) : Block q B g := by
  by_cases h3 : 3 ≤ r
  · exact Or.inr ⟨l,r-3,hl,hk,by omega,by omega,by omega⟩
  by_cases h0 : l=0
  · rw [h0,zero_mul] at he
    exact Or.inl (by omega)
  have : r=0 := by omega
  exact Or.inr ⟨l-1,B-3,by omega,by omega,by omega,le_rfl,by rw [he,this]; ring⟩

/-- Three consecutive choices B=q,q−1,q+1 suffice in each new maximum band. -/
theorem three_widths {q δ g : ℤ} (hq : 28 ≤ q) (hd : -1 ≤ δ) (he : δ ≤ 1)
    (hg : 0 ≤ g) (hu : g < q*q) (hl : δ = -1 → g < q*(q-1)) :
    Block q q g ∨
    Block q (q-1) (g-(if δ = -1 then 0 else q+δ)) ∨
    Block q (q+1) (g-(if δ = 1 then 0 else q+δ)) := by
  let k := g/q
  let u := g%q
  have hq' : 0 < q := by omega
  have kr : 0 ≤ k := Int.ediv_nonneg hg hq'.le
  have ku : k < q := by
    unfold k
    exact (Int.ediv_lt_iff_lt_mul hq').mpr hu
  have kl : δ = -1 → k < q-1 := by
    intro h
    unfold k
    apply (Int.ediv_lt_iff_lt_mul hq').mpr
    rw [mul_comm]
    exact hl h
  have ur : 0 ≤ u := Int.emod_nonneg g (by omega)
  have ub : u < q := Int.emod_lt_of_pos g hq'
  have eq : g=k*q+u := by
    unfold k u
    rw [mul_comm,add_comm,Int.emod_add_mul_ediv]
  by_cases hx : k=0 ∨ u=0 ∨ 3 ≤ u
  · exact Or.inl (accepted (by omega) kr (by omega) ur ub hx eq)
  have kc : 1 ≤ k := by omega
  have uc : 1 ≤ u ∧ u ≤ 2 := by omega
  let r := k+u-1-δ
  let s := u-k+1-δ
  have low : g-(if δ = -1 then 0 else q+δ) =
      (if δ = -1 then k else k-1)*(q-1)+r := by
    unfold r
    split <;> subst_vars <;> nlinarith
  have high : g-(if δ = 1 then 0 else q+δ) =
      (if δ = 1 then k else k-1)*(q+1)+s := by
    unfold s
    split <;> subst_vars <;> nlinarith
  let j := if δ = -1 then k else k-1
  let l := if δ = 1 then k else k-1
  have je : j = k ∧ δ = -1 ∨ j=k-1 ∧ δ ≠ -1 := by unfold j; split <;> omega
  have le : l = k ∧ δ = 1 ∨ l=k-1 ∧ δ ≠ 1 := by unfold l; split <;> omega
  change _ = j*(q-1)+r at low
  change _ = l*(q+1)+s at high
  right
  by_cases h1 : r < q-1 ∧ (j=0 ∨ r=0 ∨ 3 ≤ r)
  · exact Or.inl (accepted (q:=q) (l:=j) (by omega) (by omega) (by omega) (by unfold r; omega) h1.1 h1.2 low)
  by_cases h2 : r=q-1
  · left
    apply accepted (q:=q) (B:=q-1) (l:=j+1) (r:=0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rw [low,h2]; ring
  right
  have cases : (0 ≤ s ∧ s < q+1 ∧ (l=0 ∨ s=0 ∨ 3 ≤ s)) ∨
      (1 ≤ l ∧ 3 ≤ s+(q+1) ∧ s < 0) := by
    unfold r at h1 h2
    unfold s
    omega
  rcases cases with h | h
  · exact accepted (q:=q) (l:=l) (by omega) (by omega) (by omega) h.1 h.2.1 h.2.2 high
  · apply accepted (q:=q) (B:=q+1) (l:=l-1) (r:=s+(q+1)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    rw [high]; ring


/-- Moving the two outer parameters by three changes the product by 9B or 12B. -/
theorem shift_block {q B g D : ℤ} (hq : 28 ≤ q)
    (hd : D=9 ∨ D=12) (hg : Block q B g) :
    (0 ≤ g ∧ g ≤ 2) ∨
    ∃ j k t : ℤ, (j=0 ∨ j=D) ∧ 0 ≤ k ∧ k ≤ q-8 ∧ 0 ≤ t ∧ t ≤ B-3 ∧
      g=j*B+k*B+t+3 := by
  rcases hg with h|⟨k,t,hk,hu,ht,hv,he⟩
  · exact Or.inl h
  right
  by_cases h : k ≤ q-8
  · exact ⟨0,k,t,Or.inl rfl,hk,h,ht,hv,by rw [zero_mul,zero_add,he]⟩
  exact ⟨D,k-D,t,Or.inr rfl,by omega,by omega,ht,hv,by rw [he]; ring⟩

theorem capacities {q : ℤ} (hq : 28 ≤ q) :
    (q+1)^3+282 ≤ 4*(q-8)*((q-4)*(q-9)-3*(q-8)) ∧
    (q+1)^3+282 ≤ 4*(q-6)*(q-5)*(q-4) := by
  have h1 : 0 ≤ q-28 := by omega
  have h2 := pow_nonneg h1 2
  have h3 := pow_nonneg h1 3
  constructor <;> linarith

theorem cap_height {n m r j k H w : ℤ} (_hn : 12 ≤ n)
    (_hm : 20 ≤ m) (hr : 20 ≤ r) (hs : m=r+6*j) (hj : 0 ≤ j)
    (hw : 3*w+k ≤ 27) (hk : 0 ≤ k) (hh : 4*H=n+j+k-w) (hu : m ≤ 18*n-282) :
    2 ≤ H ∧ H+6+w ≤ n ∧ n ≤ 4*H+w := by omega

end FromTwenty
