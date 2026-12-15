module
public import GroemerDisks.Pair
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

/-- Among separated systems of n centers, the candidate is a minimum.
All minimizers have the claimed perimeter and a tiling or a single contact. -/
def Sharp (n : ℕ) : Prop :=
  IsLeast {v : ℝ | ∃ S : Finset ℂ, S.card=n ∧ separated S ∧ objective S=v}
    (candidate n (bestSteps n)+π) ∧
  ∀ S : Finset ℂ, S.card=n → separated S →
    ((∀ T : Finset ℂ, T.card=n → separated T → objective S ≤ objective T) ↔
      UnitMesh S (bestSteps n)) ∧
    ((∀ T : Finset ℂ, T.card=n → separated T → objective S ≤ objective T) →
     hullLength S=2*(bestSteps n:ℝ) ∧
     ((n=2 ∧ ∃ p q : ℂ, S={p,q} ∧ dist p q=2) ∨ Tiled S))

theorem sharp_of_upper {n : ℕ} (hn : 2 ≤ n)
    (upper : ∃ S : Finset ℂ, S.card=n ∧ separated S ∧
      objective S ≤ candidate n (bestSteps n)+π) : Sharp n := by
  have hh (A : Finset ℂ) (ha : A.card=n) (hs : separated A) :
      candidate n (bestSteps n)+π ≤ objective A ∧
      (objective A=candidate n (bestSteps n)+π ↔ UnitMesh A (bestSteps n)) := by
    have h := all_sites hs (by omega)
    rwa [Claim,ha] at h
  obtain ⟨A,ha,hA,ua⟩ := upper
  refine ⟨⟨⟨A,ha,hA,le_antisymm ua (hh A ha hA).1⟩,?_⟩,?_⟩
  · rintro _ ⟨T,ht,hs,rfl⟩
    exact (hh T ht hs).1
  intro T ht hs
  obtain ⟨lo,hiff⟩ := hh T ht hs
  constructor
  · refine ⟨fun opt => hiff.mp (le_antisymm ((opt _ ha hA).trans ua) lo),?_⟩
    intro hk U hu hU
    rw [hiff.mpr hk]
    exact (hh U hu hU).1
  intro hopt
  have hm := hiff.mp (le_antisymm ((hopt _ ha hA).trans ua) lo)
  have hl : hullLength T = 2*(bestSteps n:ℝ) := by
    obtain ⟨_,_,_,_,i⟩ := hm
    exact i.2.1
  refine ⟨hl,?_⟩
  rcases hn.eq_or_lt with e|e
  · subst e
    obtain ⟨p,q,hp,he⟩ := Finset.card_eq_two.mp ht
    left
    refine ⟨rfl,p,q,he,?_⟩
    rw [two_steps,(pair_formula hs hp he).2] at hl
    norm_num at hl
    linarith
  right
  exact hm.tiles (by rw [ht]; exact step_room e)

theorem sharp_of_frames {n : ℕ} (hn : 2 ≤ n)
    (hf : 3 ≤ n → ∃ f : Frame, f.realizes n (bestSteps n)) : Sharp n := by
  apply sharp_of_upper hn
  rcases hn.eq_or_lt with e|e
  · subst e
    obtain ⟨S,hs,h,hh⟩ := pair_witness
    exact ⟨S,hs,h,hh.le⟩
  obtain ⟨f,h⟩ := hf e
  have hc := h.1
  have hp := h.2.2.2.2.1
  rw [f.perimeter_formula] at hp
  have hk : f.stepsCount=bestSteps n := by
    exact_mod_cast (show (f.stepsCount:ℝ)=bestSteps n by linarith)
  have hu := frame_upper f (by omega) (by rw [hc,hk]; exact step_room e)
  rw [hc,hk] at hu
  exact ⟨f.centers,hc,f.separation,hu⟩

/-- The only external assertion in this version is Dickson's classical
representation theorem, stated explicitly as a hypothesis. -/
theorem sharp_of_dickson (dickson : ∀ d : ℕ, Arithmetic.Classified d)
    (n : ℕ) (hn : 2 ≤ n) : Sharp n :=
  sharp_of_frames hn (fun h => Arithmetic.frames h (fun _ => dickson _))

/-- Unconditional, including attainment for every size in the interval. -/
theorem through_million (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 1000000) : Sharp n :=
  sharp_of_frames hn (fun h => Arithmetic.million_frames h hu)

/-- Explicit verification of the geometric rigidity of the first exception. -/
theorem tiled_121 (S : Finset ℂ) (hs : separated S) (hn : S.card=121)
    (ho : ∀ T : Finset ℂ, T.card=121 → separated T → objective S ≤ objective T) :
    objective S=74+203*√3+π ∧ hullLength S=74 ∧ Tiled S := by
  obtain ⟨a,b⟩ := (through_million 121 (by decide) (by decide)).2 S hn hs
  have eq := (all_121 S hs hn).2.mpr (by simpa only [steps_121] using a.mp ho)
  obtain ⟨h,c⟩ := b ho
  rw [steps_121] at h
  exact ⟨eq,by norm_num at h; exact h,c.resolve_left (by simp)⟩

end GroemerDisks.Plane.Net
end

