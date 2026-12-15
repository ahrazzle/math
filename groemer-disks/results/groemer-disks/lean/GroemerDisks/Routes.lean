module
public import GroemerDisks.Stability

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Finite sums for the near-minimum theorem. A route uses each face
at most once, with unused faces padded by zero chords. -/

structure Chord where
  f : Face
  model : ℝ
  mid : ℝ
  actual : ℝ
  small : model ≤ 2
  upper : mid ≤ f.baseRatio*model
  lower : f.altRatio*model ≤ mid
  compare : |actual-mid| ≤ f.extra

def spent (fs : List Face) : ℝ := areaSum fs-(fs.length:ℝ)*√3
def modelSum (u : List Chord) := (u.map Chord.model).sum
def actualSum (u : List Chord) := (u.map Chord.actual).sum

theorem route_cost (u : List Chord) (fs : List Face)
    (matchup : (u.map Chord.f).Perm fs)
    (ha : ∀ f ∈ fs, f.x ≤ π/2) :
    actualSum u-modelSum u ≤ κ*spent fs ∧
    modelSum u-actualSum u ≤ 10/7*spent fs := by
  have hm : spent fs=spent (u.map Chord.f) := by
    rw [spent,spent,← matchup.length_eq,areaSum,areaSum,(matchup.map Face.area).sum_eq]
  have hu : ∀ f ∈ u.map Chord.f, f.x ≤ π/2 :=
    fun f h => ha f (matchup.mem_iff.mp h)
  rw [hm]
  clear matchup hm
  induction u with
  | nil => simp [actualSum,modelSum,spent,areaSum]
  | cons a u ih =>
    have h := a.f.chord_cost (hu _ (by simp)) a.small a.upper a.lower a.compare
    obtain ⟨h1,h2⟩ := ih (fun f hf => hu f (by simp [hf]))
    simp only [actualSum,modelSum,spent,areaSum,List.map_cons,List.sum_cons,
      List.length_cons,Nat.cast_add,Nat.cast_one] at h1 h2 ⊢
    constructor <;> linarith [h.1,h.2]

theorem all_acute {fs : List Face} (h : scale*errSum fs < 1/2) :
    ∀ f ∈ fs, f.x ≤ π/2 := by
  intro f hf
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hf
  rw [show errSum (u++f::v)=errSum u+(f.dev+errSum v) by simp [errSum]] at h
  have he : f.x-π/3 ≤ f.dev := le_max_left _ _
  apply le_of_mul_le_mul_left _ scale_pos
  linarith [scale_pi,mul_le_mul_of_nonneg_left he scale_pos.le,
    mul_nonneg scale_pos.le (err_nonneg u),mul_nonneg scale_pos.le (err_nonneg v)]

namespace Mesh
variable {n : ℕ} (m : Mesh n)

def excess : ℝ := m.A+m.P-candidate n (bestSteps n)

/-- This extra geometric estimate is needed only for exceptional n, at
r = 1. It comes from a vertex of low degree and its opposite edges. -/
def StarBound : Prop := Exceptional n (threshold n) → m.r=1 →
  candidate n m.b+3*alpha ≤ m.A+m.P

theorem near_steps (hn : 2 ≤ n) (h : m.excess < alpha) (hs : m.StarBound) :
    m.b=bestSteps n ∧ m.error < 1/2 := by
  have hu : m.A+m.P < candidate n (bestSteps n)+alpha := by unfold excess at h;linarith
  have hk : threshold n ≤ m.b+m.r := floor_bound (threshold_bounds hn).1 (isoperimetric (peel_bounds m.peels).1)
  have hd : (m.b:ℝ)+2*m.error < (bestSteps n:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ alpha_pos.le
    have hi := m.basic.1
    unfold candidate at hu hi
    linarith
  have hr := m.error_lower
  have hi : m.b+2*m.r < bestSteps n+1 := by
    have hh : (m.b:ℝ)+2*(m.r:ℝ) < (bestSteps n:ℝ)+1 := by linarith
    exact_mod_cast hh
  have hl : m.b=bestSteps n := by
    by_cases he : Exceptional n (threshold n)
    · have hq : bestSteps n = threshold n+1 := by rw [bestSteps,ite_eq_left he]
      have hr0 : m.r=0 := by
        by_contra hh
        have hh1 : m.r=1 := by omega
        have ho := hs he hh1
        have hb : bestSteps n=m.b+2 := by omega
        rw [hb] at hu
        simp only [candidate,Nat.cast_add,Nat.cast_ofNat] at hu ho
        linarith
      have hsm : m.error < 1 := by
        have hx : (threshold n:ℝ) ≤ m.b := by
          exact_mod_cast (by omega : threshold n ≤ m.b)
        rw [hq,Nat.cast_add,Nat.cast_one] at hd
        linarith
      have hf := round_small m.paved hsm
      have hg : ¬Exceptional n m.b := (repr_bound m.euler hf).2
      have hx : threshold n ≠ m.b := fun q => hg (q ▸ he)
      omega
    have hq : bestSteps n = threshold n := by rw [bestSteps,ite_eq_right he]
    omega
  exact ⟨hl,by rw [hl] at hd;linarith⟩

/-- Given two straightest routes, one in the model and one in the trimmed
graph, the distance estimates use the total area excess only once. -/
theorem distance_stability (hn : 2 ≤ n) (h : m.excess < alpha) (hs : m.StarBound)
    (u v : List Chord) (hu : (u.map Chord.f).Perm (faces m.tiles))
    (hv : (v.map Chord.f).Perm (faces m.tiles)) {a b : ℝ}
    (hu1 : modelSum u=b) (hu2 : a ≤ actualSum u)
    (hv1 : b ≤ modelSum v) (hv2 : actualSum v ≤ a + stretchSum m.removed) :
    a-b ≤ κ*m.excess ∧ b-a ≤ 10/7*m.excess := by
  obtain ⟨hb,he⟩ := m.near_steps hn h hs
  unfold error at he
  have ha : scale*errSum (faces m.tiles) < 1/2 :=
    by linarith [debt_nonneg (exterior m.first m.rest)]
  have h1 := (route_cost u _ hu (all_acute ha)).1
  have h2 := (route_cost v _ hv (all_acute ha)).2
  have heul : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,Mesh.b]
    exact_mod_cast m.euler
  have hp : 2*(m.b:ℝ) ≤ m.outline := (border_min m.paved.lengths).1
  have ht : spent (faces m.tiles)+ (areaSum m.removed-stretchSum m.removed) ≤ m.excess := by
    rw [excess,← hb,candidate,alpha,A,P,spent]
    linarith [congrArg (fun x => x*√3) heul]
  have hd : spent (faces m.tiles) ≤ m.excess := by
    have g := m.cuts.account.1
    have z := mul_nonneg (show 0 ≤ 2*(2-√3) by linarith [rt3_bounds.2])
      (debt_nonneg (exterior m.first m.rest))
    linarith
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hd (by linarith [kappa_gt] : 0 ≤ κ)],
    by linarith [m.cuts.detour]⟩

end Mesh

end GroemerDisks
end

