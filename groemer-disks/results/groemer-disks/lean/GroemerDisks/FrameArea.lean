module
public import GroemerDisks.Hull

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Exact boundary lengths and polygon areas. -/
namespace Frame
variable (f : Frame)

theorem perimeter_formula : perimeter (steps f.start f.rest) = 2*(f.stepsCount:ℝ) := by
  have length (x y u v r : ℝ) (hr : 0 ≤ r)
      (he : (x-u)^2+(x-u)*(y-v)+(y-v)^2=r^2) :
      ‖pt x y - pt u v‖=2*r := by
    have h := metric x y u v
    rw [dist_eq_norm,he] at h
    nlinarith [norm_nonneg (pt x y-pt u v)]
  have hl : (f.l:ℝ) ≤ f.p := by exact_mod_cast f.lp
  have hm : (f.l:ℝ) ≤ f.q := by exact_mod_cast f.lq
  have hh : (f.h:ℝ) ≤ f.q := by exact_mod_cast f.hq
  have hi : (f.h:ℝ) ≤ f.p := by exact_mod_cast f.hp
  simp only [perimeter,start,rest,steps,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,edge_count]
  rw [length _ _ _ _ (f.l:ℝ) (by positivity) (by ring),
      length _ _ _ _ (f.p-f.l:ℝ) (by linarith) (by ring),
      length _ _ _ _ (f.q-f.h:ℝ) (by linarith) (by ring),
      length _ _ _ _ (f.h:ℝ) (by positivity) (by ring),
      length _ _ _ _ (f.p-f.h:ℝ) (by linarith) (by ring),
      length _ _ _ _ (f.q-f.l:ℝ) (by linarith) (by ring)]
  ring

theorem area_formula : shoelace f.start f.rest/2 =
    (2*(f.p:ℝ)*f.q-(f.l:ℝ)^2-(f.h:ℝ)^2)*√3 := by
  simp only [shoelace,start,rest,det,pt]
  ring

theorem value : shoelace f.start f.rest/2 + perimeter (steps f.start f.rest)
    = candidate f.centers.card f.stepsCount := by
  have ht := f.count
  have he : 2*(f.lattice.card:ℝ) + f.l*((f.l:ℝ)+1)+f.h*((f.h:ℝ)+1)=
      2*((f.p:ℝ)+1)*((f.q:ℝ)+1) := by exact_mod_cast ht
  rw [f.area_formula,f.perimeter_formula,candidate,alpha,f.centers_card,f.edge_count]
  linarith [congrArg (· * √3) he]

theorem discriminant :
    ((f.stepsCount:ℤ)+3)^2+3 = 12*(f.centers.card:ℤ) +
      ((f.p+f.q:ℤ)-2*(f.l+f.h))^2+3*((f.p:ℤ)-f.q)^2+3*((f.l:ℤ)-f.h)^2 := by
  have ht : 2*(f.lattice.card:ℤ) + f.l*((f.l:ℤ)+1)+f.h*((f.h:ℤ)+1)=
      2*((f.p:ℤ)+1)*((f.q:ℤ)+1) := by exact_mod_cast f.count
  have hb : (f.stepsCount:ℤ)=2*((f.p:ℤ)+f.q)-(f.l+f.h:ℤ) := by
    unfold stepsCount
    rw [Nat.cast_sub (by have := f.lp; have := f.hq; omega)]
    push_cast
    ring
  rw [f.centers_card,hb]
  linarith

def realizes (n b : ℕ) : Prop :=
    f.centers.card=n ∧ separated f.centers ∧
    convexHull ℝ (↑f.centers : Set ℂ)=f.region ∧ convexHull ℝ f.corners=f.region ∧
    perimeter (steps f.start f.rest)=2*(b:ℝ) ∧
    shoelace f.start f.rest/2+perimeter (steps f.start f.rest)+π=candidate n b+π

theorem realizes_own : f.realizes f.centers.card f.stepsCount :=
  ⟨rfl,f.separation,f.hull.1,f.hull.2,f.perimeter_formula,congrArg (· + π) f.value⟩

theorem compare {n : ℕ} (hn : 2 ≤ n) (hf : f.realizes n (bestSteps n))
    (z : ℂ) (zs : List ℂ) (d : Drawing n (steps z zs)) :
    shoelace f.start f.rest / 2 + perimeter (steps f.start f.rest) + π ≤
      shoelace z zs / 2 + perimeter (steps z zs) + π ∧
    (shoelace z zs / 2 + perimeter (steps z zs) + π =
      shoelace f.start f.rest / 2 + perimeter (steps f.start f.rest) + π ↔
      d.optimal (bestSteps n)) := by
  rw [hf.2.2.2.2.2]
  exact coordinates hn z zs d
end Frame

end GroemerDisks.Plane
end

