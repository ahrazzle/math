module
public import GroemerDisks.Tables
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

namespace Arithmetic

def hit (n a : ℕ) : Bool :=
  let p := a/4096
  let q := a/256%16
  let l := a/16%16
  let u := a%16
  let b := 2*(p+q)-(l+u)
  decide (l ≤ p ∧ l ≤ q ∧ u ≤ p ∧ u ≤ q ∧
    2*n+l*(l+1)+u*(u+1)=2*(p+1)*(q+1) ∧ (b+2)^2+3<12*n ∧ 12*n ≤ cap b)

def seeds (n : ℕ) : List ℕ → Bool
  | [] => true
  | a::ls => hit n a && seeds (n+1) ls

theorem get_seed {n i : ℕ} {ls : List ℕ} (h : seeds i ls = true)
    (hl : i ≤ n) (hu : n < i+ls.length) : ∃ a, hit n a=true := by
  induction ls generalizing i with
  | nil => simp at hu; omega
  | cons a ls ih =>
    rw [seeds,Bool.and_eq_true] at h
    rw [List.length_cons] at hu
    rcases hl.eq_or_lt with e|e
    · exact ⟨a,e ▸ h.1⟩
    exact ih h.2 (by omega) (by omega)

theorem short_frames {n : ℕ} (hn : 3 ≤ n) (hu : n ≤ 90) :
    ∃ f : Frame, f.realizes n (bestSteps n) := by
  obtain ⟨a,h⟩ := get_seed (show seeds 3 seedData = true by decide +kernel) hn
    (by rw [show seedData.length=88 by decide +kernel]; omega)
  unfold hit at h
  dsimp only at h
  obtain ⟨lp,lq,hp,hq,num,low,high⟩ := of_decide_eq_true h
  let f : Frame := ⟨_,_,_,_,lp,lq,hp,hq⟩
  have ht := f.count
  have hc : f.centers.card=n := by
    rw [f.centers_card]
    dsimp only [f] at ht ⊢
    omega
  have hg := threshold_bounds (show 2 ≤ n by omega)
  have hb : f.stepsCount=threshold n := le_antisymm (floor_bound low hg.2) (floor_bound hg.1 high)
  have hx : ¬Exceptional n (threshold n) := by
    rintro ⟨j,m,he⟩
    have he' : ((threshold n:ℤ)+3)^2+3=12*(n:ℤ)+9^(j+1)*(3*(m:ℤ)+2) := by exact_mod_cast he
    have hd := f.discriminant
    rw [hc,hb] at hd
    apply no_form ((f.p+f.q:ℤ)-2*(f.l+f.h)) ((f.p:ℤ)-f.q) ((f.l:ℤ)-f.h) m (j+1)
    unfold form
    linarith
  have hw := f.realizes_own
  rw [hc,hb] at hw
  rw [bestSteps,ite_eq_right hx]
  exact ⟨f,hw⟩

end Arithmetic

end GroemerDisks.Plane.Net
end

