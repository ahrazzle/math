module
public import GroemerDisks.Seeds
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

namespace Arithmetic

def delta (n : ℕ) := cap (bestSteps n) - 12*n

theorem range_steps {n : ℕ} :
    threshold n ≤ bestSteps n ∧ bestSteps n ≤ threshold n+1 := by
  unfold bestSteps
  split <;> omega

theorem delta_eq {n : ℕ} (hn : 2 ≤ n) : cap (bestSteps n) = 12*n+delta n := by
  have hh := (threshold_bounds hn).2
  unfold delta cap at *
  have := Nat.pow_le_pow_left (Nat.add_le_add_right (range_steps (n:=n)).1 3) 2
  omega

theorem delta_bound {n : ℕ} (hn : 2 ≤ n) : delta n ≤ 4*bestSteps n+7 := by
  have h1 := (threshold_bounds hn).1
  have h2 := Nat.pow_le_pow_left (show bestSteps n+1 ≤ threshold n+2 by
    have := (range_steps (n:=n)).2
    omega) 2
  have he := delta_eq hn
  unfold cap at he
  nlinarith

theorem mod_three (a : ℕ) : (a^2%3=0 ∧ a%3=0) ∨ a^2%3=1 := by
  rw [sq,Nat.mul_mod]
  have h : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> decide

theorem skip {n : ℕ} (h : Exceptional n (threshold n)) :
    ¬Exceptional n (threshold n+1) := by
  obtain ⟨j,m,hj⟩ := h
  rintro ⟨k,r,hk⟩
  rw [pow_succ' 9,mul_assoc] at hj hk
  rcases mod_three (threshold n+3) with h|h <;>
    rcases mod_three (threshold n+1+3) with g|g <;> omega

theorem admissible {n : ℕ} (hn : 2 ≤ n) : ¬∃ j m : ℕ, delta n=9^j*(3*m+2) := by
  rintro ⟨j,m,hj⟩
  have he := delta_eq hn
  unfold cap at he
  rw [hj] at he
  cases j with
  | zero =>
    rw [pow_zero,one_mul] at he
    rcases mod_three (bestSteps n+3) with h|h <;> omega
  | succ j =>
    have ex : Exceptional n (bestSteps n) := ⟨j,m,he⟩
    unfold bestSteps at ex
    split at ex
    · exact skip (by assumption) ex
    contradiction

theorem large_frame {n : ℕ} (hn : 91 ≤ n) (hd : Classified (delta n)) :
    ∃ f : Frame, f.realizes n (bestSteps n) := by
  have hn' : 2 ≤ n := by omega
  have he := delta_eq hn'
  unfold cap at he
  have hs : 30 ≤ bestSteps n := by
    by_contra! h
    have ht := Nat.pow_le_pow_left (show bestSteps n + 3 ≤ 32 by omega) 2
    omega
  obtain ⟨x,y,z,h⟩ := hd.resolve_right (admissible hn')
  have hi : 7*delta n ≤ (bestSteps n)^2 := by
    have ht := delta_bound hn'
    nlinarith [Nat.mul_le_mul hs hs]
  apply of_rep (x:=x) (y:=y) (z:=z)
  · rw [← h]
    exact_mod_cast he
  rw [← h]
  exact_mod_cast hi

theorem frames {n : ℕ} (hn : 3 ≤ n) (hd : 91 ≤ n → Classified (delta n)) :
    ∃ f : Frame, f.realizes n (bestSteps n) := by
  rcases le_or_gt n 90 with h|h
  · exact short_frames hn h
  exact large_frame h (hd h)

theorem million_frames {n : ℕ} (hn : 3 ≤ n) (hu : n ≤ 1000000) :
    ∃ f : Frame, f.realizes n (bestSteps n) := by
  apply frames hn
  intro _
  apply classify
  have hh := delta_bound (n:=n) (by omega)
  have hl := (threshold_bounds (n:=n) (by omega)).1
  have hb := (range_steps (n:=n)).2
  by_contra! h
  have ht := Nat.pow_le_pow_left (show 3465 ≤ threshold n+2 by omega) 2
  omega
end Arithmetic

end GroemerDisks.Plane.Net
end

