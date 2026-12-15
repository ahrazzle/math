module
import FromTwenty
open FromTwenty

theorem checked_three (q δ g : ℤ) (hq : 28 ≤ q) (hd : -1 ≤ δ) (he : δ ≤ 1)
    (hg : 0 ≤ g) (hu : g < q*q) (hl : δ = -1 → g < q*(q-1)) :
    let usable := fun B d : ℤ =>
      (0 ≤ d ∧ d ≤ 2) ∨
      ∃ k t : ℤ, 0 ≤ k ∧ k ≤ q+1 ∧ 0 ≤ t ∧ t ≤ B-3 ∧ d=k*B+t+3
    usable q g ∨ usable (q-1) (g-(if δ = -1 then 0 else q+δ)) ∨
      usable (q+1) (g-(if δ = 1 then 0 else q+δ)) :=
  three_widths hq hd he hg hu hl

#print FromTwenty.Block
#print axioms FromTwenty.three_widths
#print axioms checked_three
#print axioms FromTwenty.shift_block
#print axioms FromTwenty.capacities
#print axioms FromTwenty.cap_height
