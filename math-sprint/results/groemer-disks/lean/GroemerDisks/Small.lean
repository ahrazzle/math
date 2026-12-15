module
public import GroemerDisks.FrameArea
public import GroemerDisks.Prices

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Small
open Real
set_option maxHeartbeats 3500000

/-- First and second lattice perimeters in steps, for 3 through 13 sites.
A square can give an earlier second area than the second lattice perimeter. -/
def first (n : ℕ) := [0,0,0,3,4,5,6,6,7,8,8,9,9,10][n]?.getD 0
def nextFrame (n : ℕ) := [0,0,0,4,6,8,10,7,8,9,9,11,10,13][n]?.getD 0
def units (n : ℕ) := [0,0,0,1,2,2,2,1,1,1,1,2,1,3][n]?.getD 0

private def count (p q l h : ℕ) :=
   (2*(p+1)*(q+1) - (l*(l+1)+h*(h+1)))/2

private theorem counted (f : Frame) : count f.p f.q f.l f.h=f.centers.card := by
  rw [f.centers_card]
  unfold count
  have := f.count
  omega

private def test (p q l h : ℕ) : Bool :=
  let n := count p q l h
  let b := 2*(p+q)-(l+h)
  decide (n < 3 ∨ 13 < n ∨ b=first n ∨ nextFrame n ≤ b)

private theorem table :
    (List.range 7).all (fun p => (List.range 7).all (fun q =>
      (List.range (min p q + 1)).all (fun l =>
        (List.range (min p q + 1)).all (fun h => test p q l h)))) = true := by
  decide +kernel

theorem unit_table {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 13) :
    first n < nextFrame n ∧ nextFrame n ≤ 13 ∧
      first n+units n = (if 4 ≤ n ∧ n ≤ 6 then n+2 else nextFrame n) := by
  have h : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- A finite test with an a priori bound. A perimeter smaller than the
second entry is at most 12, so neither rectangle side can exceed six. -/
theorem classify (f : Frame) {n : ℕ} (hc : f.centers.card=n)
    (hn : 3 ≤ n) (hm : n ≤ 13) :
    f.stepsCount=first n ∨ nextFrame n ≤ f.stepsCount := by
  rcases le_or_gt (nextFrame n) f.stepsCount with h|h
  · exact Or.inr h
  have hs := h.trans_le (unit_table hn hm).2.1
  unfold Frame.stepsCount at hs
  have hl := f.lp
  have hr := f.lq
  have ht := f.hp
  have hv := f.hq
  have hp : f.p ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hq : f.q ∈ List.range 7 := List.mem_range.mpr (by omega)
  have h1 : f.l ∈ List.range (min f.p f.q+1) := List.mem_range.mpr (by omega)
  have h2 : f.h ∈ List.range (min f.p f.q+1) := List.mem_range.mpr (by omega)
  have hx := table
  simp only [List.all_eq_true] at hx
  have hx' := hx f.p hp f.q hq f.l h1 f.h h2
  simp only [test, counted, hc, decide_eq_true_eq] at hx'
  exact hx'.resolve_left hn.not_gt |>.resolve_left hm.not_gt

private theorem produce (p q l h n b : ℕ) (hp : l ≤ p) (hq : l ≤ q)
    (hr : h ≤ p) (hs : h ≤ q) (hn : count p q l h = n)
    (hb : 2*(p+q)-(l+h)=b) : ∃ f : Frame, f.realizes n b := by
  let f : Frame := ⟨p,q,l,h,hp,hq,hr,hs⟩
  have hc : f.centers.card=n := (counted f).symm.trans hn
  have hb' : f.stepsCount=b := hb
  exact ⟨f,by have hv := f.realizes_own; rwa [hc,hb'] at hv⟩

/-- Each listed value is realized with actual separated coordinates,
convex-hull identities and the shoelace and perimeter formulas. -/
theorem realize {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 13) :
    (∃ f : Frame, f.realizes n (first n)) ∧ ∃ f : Frame, f.realizes n (nextFrame n) := by
  have h : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · constructor
    · apply produce 1 1 1 0 <;> decide
    apply produce 2 2 2 2 <;> decide
  · constructor
    · apply produce 1 2 1 1 <;> decide
    apply produce 3 3 3 3 <;> decide
  · constructor
    · apply produce 2 2 2 1 <;> decide
    apply produce 4 4 4 4 <;> decide
  · constructor
    · apply produce 2 2 2 0 <;> decide
    apply produce 5 5 5 5 <;> decide
  · constructor
    · apply produce 2 2 1 1 <;> decide
    apply produce 3 3 3 2 <;> decide
  · constructor
    · apply produce 2 3 2 1 <;> decide
    apply produce 3 4 3 3 <;> decide
  · constructor
    · apply produce 3 3 3 1 <;> decide
    apply produce 4 4 4 3 <;> decide
  · constructor
    · apply produce 3 3 2 2 <;> decide
    apply produce 3 3 3 0 <;> decide
  · constructor
    · apply produce 3 4 3 2 <;> decide
    apply produce 5 5 5 4 <;> decide
  · constructor
    · apply produce 3 3 2 1 <;> decide
    apply produce 4 4 4 2 <;> decide
  · constructor
    · apply produce 3 4 3 1 <;> decide
    apply produce 6 6 6 5 <;> decide

theorem best_eq {n : ℕ} (hn : 3 ≤ n) (hm : n ≤ 13) : bestSteps n = first n := by
  have hl : (first n+2)^2+3 < 12*n ∧ 12*n ≤ cap (first n) := by
    have h : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hg := threshold_bounds (show 2 ≤ n by omega)
  have ht : threshold n = first n := le_antisymm (floor_bound hg.1 hl.2) (floor_bound hl.1 hg.2)
  obtain ⟨f,hf⟩ := (realize hn hm).1
  have hc := hf.1
  have hb := hf.2.2.2.2.1
  rw [f.perimeter_formula] at hb
  have hs : f.stepsCount=first n := by
    exact_mod_cast (show (f.stepsCount:ℝ)=first n by linarith)
  have hx : ¬Exceptional n (threshold n) := by
    rintro ⟨j,m,he⟩
    have he' : ((threshold n:ℤ)+3)^2+3=12*(n:ℤ)+9^(j+1)*(3*(m:ℤ)+2) := by exact_mod_cast he
    have hd := f.discriminant
    rw [hc,hs,← ht] at hd
    apply no_form ((f.p+f.q:ℤ)-2*(f.l+f.h)) ((f.p:ℤ)-f.q) ((f.l:ℤ)-f.h) m (j+1)
    unfold form
    linarith
  rwa [bestSteps,ite_eq_right hx]

/-- The budget at 13 sites. The input on S is the strict short-edge
price estimate, unless every retained length is exactly two. -/
theorem spread_limit {S U : ℝ} (hu : U ≤ 3*alpha) (hs : S=0 ∨ 2*β*S < U) :
    S < π/4 := by
  rcases hs with h|h
  · rw [h]; linarith [pi_pos]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ β by linarith [beta_bounds.1])
  unfold alpha at hu
  linarith [beta_pi]

/-- A long pair leaves too little for either type of internal vertex.
The two comparison triangles cost at least 0.64 F above the square.
z measures the maximum compensation available from outside. -/
theorem no_long_pair {F z : ℝ} (hf : 0 ≤ F) (hz : 0 ≤ z)
    (hu : 2*alpha+0.64*F+2*β*z ≤ 3*alpha)
    (hv : π/12 < z ∨ π/6 ≤ F/2+z) : False := by
  have hp := mul_nonneg (sub_nonneg.mpr beta_bounds.1.le) hz
  have hb : 2*β*(π/12)=alpha := by unfold alpha; linarith [beta_pi]
  have ha : alpha < 0.268 := by unfold alpha; linarith [rt3_bounds.1]
  rcases hv with h|h
  · linarith [mul_lt_mul_of_pos_left h (show 0 < β by linarith [beta_bounds.1])]
  linarith [pi_gt_d2]

section Edges
variable {ι : Type*} [DecidableEq ι] {edges A B : Finset ι} {price : ι → ℝ}

theorem separate (ha : A ⊆ edges) (hb : B ⊆ edges)
    (hp : ∀ e ∈ edges, 0 ≤ price e) (hs : ∑ e ∈ edges, price e < π/4)
    (h1 : π/6 ≤ ∑ e ∈ A, price e) (h2 : π/12 ≤ ∑ e ∈ B, price e)
    (hd : Disjoint A B) : False := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset ha hb)
    (fun e he _ => hp e he)
  rw [Finset.sum_union hd] at h
  linarith

/-- A and B are the two sets of spokes. Each edge can pay at most twice
toward the rest of the boundary. A shared spoke reduces the multiplicity
to one throughout their union by the one-chord geometry. -/
theorem shared (ha : A ⊆ edges) (hb : B ⊆ edges) (hp : ∀ e ∈ edges, 0 ≤ price e)
    (hs : ∑ e ∈ edges, price e < π/4)
    (h1 : π/6 ≤ ∑ e ∈ A, price e) (h2 : π/6 ≤ ∑ e ∈ B, price e)
    (gain : ι → ℝ) (ht : π/3 ≤ ∑ e ∈ edges, gain e)
    (hg : ∀ e ∈ edges, gain e ≤ 2*price e)
    (hc : ∀ c ∈ A, c ∈ B → ∀ e ∈ A ∪ B, gain e ≤ price e) : False := by
  have hh : ¬Disjoint A B :=
    separate ha hb hp hs h1 (by linarith [pi_pos])
  obtain ⟨c,hca,hcb⟩ := Finset.not_disjoint_iff.mp hh
  have hd := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun e => 2*price e-gain e)
    ha (fun e he _ => sub_nonneg.mpr (hg e he))
  have hl : ∑ e ∈ A, price e ≤ ∑ e ∈ A, (2*price e-gain e) := by
    apply Finset.sum_le_sum
    intro e he
    linarith [hc c hca hcb e (Finset.mem_union_left B he)]
  have hm := hl.trans hd
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hm
  linarith

end Edges
end GroemerDisks.Plane.Small
end
