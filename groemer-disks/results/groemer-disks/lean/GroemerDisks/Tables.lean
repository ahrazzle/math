module
public import GroemerDisks.Witnesses
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

namespace Arithmetic

def mark (d a : ℕ) : Bool :=
  let x := a%128
  let y := a/128%128
  let z := a/16384%128
  if x=127 then decide (d = 9^y*(3*(d/9^y/3)+2))
  else decide (d = x*x+3*y*y+3*z*z)

def block (d a : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => mark d a && block (d+1) (a/2097152) k

def grid (d : ℕ) : List ℕ → Bool
  | [] => true
  | a::ls => block d a 100 && grid (d+100) ls

set_option maxRecDepth 5000 in
set_option maxHeartbeats 12000000 in
theorem verified : grid 0 blocks = true := by decide +kernel

def Classified (d : ℕ) :=
    (∃ x y z : ℤ, (d:ℤ) = form x y z) ∨ ∃ j m : ℕ, d = 9^j*(3*m+2)

theorem mark_ok (d a : ℕ) (h : mark d a = true) : Classified d := by
  unfold mark at h
  dsimp only at h
  split at h
  · exact .inr ⟨_,_,of_decide_eq_true h⟩
  left
  refine ⟨↑(a%128),↑(a/128%128),↑(a/16384%128),?_⟩
  have hh := of_decide_eq_true h
  unfold form
  rw [pow_two,pow_two,pow_two,← mul_assoc,← mul_assoc]
  exact_mod_cast hh

theorem block_ok {n d a k : ℕ} (h : block d a k = true) (hl : d ≤ n) (hu : n < d+k) :
    Classified n := by
  induction k generalizing d a with
  | zero => omega
  | succ k ih =>
    rw [block,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with e|e
    · exact e ▸ mark_ok _ _ h.1
    exact ih h.2 (by omega) (by omega)

theorem grid_ok {n d : ℕ} {ls : List ℕ} (h : grid d ls = true) (hl : d ≤ n)
    (hu : n < d+ls.length*100) : Classified n := by
  induction ls generalizing d with
  | nil => simp at hu; omega
  | cons a ls ih =>
    rw [grid,Bool.and_eq_true] at h
    rw [List.length_cons] at hu
    rcases lt_or_ge n (d+100) with hh|hh
    · exact block_ok h.1 hl hh
    exact ih h.2 hh (by omega)

theorem classify {d : ℕ} (hd : d < 14000) : Classified d :=
  grid_ok verified (by omega) (by rw [show blocks.length=140 by decide +kernel]; omega)
end Arithmetic

end GroemerDisks.Plane.Net
end

