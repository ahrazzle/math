module
public import GroemerDisks.Coarse
public import GroemerDisks.Inverse
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

/-- The six directed sides support the actual finite set of lattice sites,
including the cases of zero length sides. -/
theorem frame_outline (f : Frame) : Outline f.centers f.start f.rest f.start := by
  have hl : (f.l:ℝ) ≤ f.p := by exact_mod_cast f.lp
  have hm : (f.l:ℝ) ≤ f.q := by exact_mod_cast f.lq
  have hh : (f.h:ℝ) ≤ f.q := by exact_mod_cast f.hq
  have hi : (f.h:ℝ) ≤ f.p := by exact_mod_cast f.hp
  have inS (x : ℂ) (h : x ∈ f.rest) : x ∈ f.centers := f.corners_centers h
  simp only [Frame.rest,Outline]
  refine ⟨inS _ (by simp [Frame.rest]),?_,inS _ (by simp [Frame.rest]),?_,
    inS _ (by simp [Frame.rest]),?_,inS _ (by simp [Frame.rest]),?_,
    inS _ (by simp [Frame.rest]),?_,inS _ (by simp [Frame.rest]),?_,True.intro,
    inS _ (by simp [Frame.rest])⟩
  all_goals
    intro z hz
    obtain ⟨x,y,rfl,x0,xp,y0,yq,cl,ch⟩ := f.centers_region hz
    simp only [Frame.start,orient,det,pt,Complex.sub_re,Complex.sub_im]
  · convert mul_nonneg (show 0 ≤ 2*√3*f.l by positivity) (sub_nonneg.mpr cl) using 1
    ring
  · convert mul_nonneg (mul_nonneg (show 0 ≤ 2*√3 by positivity) (sub_nonneg.mpr hl)) y0 using 1
    ring
  · convert mul_nonneg (mul_nonneg (show 0 ≤ 2*√3 by positivity) (sub_nonneg.mpr hh))
      (sub_nonneg.mpr xp) using 1
    ring
  · convert mul_nonneg (show 0 ≤ 2*√3*f.h by positivity) (sub_nonneg.mpr ch) using 1
    ring
  · convert mul_nonneg (mul_nonneg (show 0 ≤ 2*√3 by positivity) (sub_nonneg.mpr hi))
      (sub_nonneg.mpr yq) using 1
    ring
  · convert mul_nonneg (mul_nonneg (show 0 ≤ 2*√3 by positivity) (sub_nonneg.mpr hm)) x0 using 1
    ring

theorem frame_upper (f : Frame) (hn : 2 ≤ f.centers.card)
    (ha : f.stepsCount+2 < 2*f.centers.card) :
    objective f.centers ≤ candidate f.centers.card f.stepsCount+π := by
  have hv := f.value
  have hm : (f.stepsCount:ℝ)+2 < 2*(f.centers.card:ℝ) := by exact_mod_cast ha
  have hp : 0 < shoelace f.start f.rest/2 := by
    rw [f.perimeter_formula,candidate,alpha] at hv
    linarith [mul_lt_mul_of_pos_right hm (show 0 < √3 by positivity)]
  rw [← hv]
  exact (frame_outline f).compare hp f.separation hn

theorem frame_optimal (f : Frame) (hn : 2 ≤ f.centers.card)
    (ha : f.stepsCount+2 < 2*f.centers.card)
    (hk : f.stepsCount = bestSteps f.centers.card) :
    objective f.centers = candidate f.centers.card f.stepsCount+π ∧
    UnitMesh f.centers f.stepsCount ∧
    ∀ T : Finset ℂ, separated T → T.card = f.centers.card → objective f.centers ≤ objective T := by
  have hu := frame_upper f hn ha
  have hd := all_sites f.separation hn
  rw [Claim,← hk] at hd
  have eq := le_antisymm hu hd.1
  refine ⟨eq,hd.2.mp eq,?_⟩
  intro T ht nt
  have hh := (all_sites ht (show 2 ≤ T.card by omega)).1
  rw [nt,← hk] at hh
  exact hu.trans hh

/-- Attainment and optimality in the same finite-set objective.
No drawing, area, arithmetic or triangulation input is required. -/
theorem minimum_121 :
    firstFrame.centers.card=121 ∧ separated firstFrame.centers ∧
    objective firstFrame.centers=74+203*√3+π ∧ UnitMesh firstFrame.centers 37 ∧
    ∀ T : Finset ℂ, separated T → T.card=121 →
      objective firstFrame.centers ≤ objective T ∧
      (objective T=objective firstFrame.centers ↔ UnitMesh T 37) := by
  obtain ⟨hn,hk⟩ := first_count
  obtain ⟨hv,hu,_⟩ := frame_optimal firstFrame (by omega) (by omega)
    (by rw [hn,hk,steps_121])
  rw [hn,hk,first_value] at hv
  rw [hk] at hu
  refine ⟨hn,firstFrame.separation,hv,hu,?_⟩
  intro T ht nt
  rw [hv]
  exact all_121 T ht nt

end GroemerDisks.Plane.Net
end

