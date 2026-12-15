module
public import GroemerDisks.FrameArea

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Inversion of the discriminant form, using rectangle coordinates.
Compare Kurz, Part II, Lemma 10.3. The representation itself is an input. -/
private theorem mod4 (x : ℤ) : (x%2=0 ∧ x^2%4=0) ∨ (x%2=1 ∧ x^2%4=1) := by
  rw [sq, Int.mul_emod]
  have h : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> omega

private theorem mod3 (x : ℤ) : (x%3=0 ∧ x^2%3=0) ∨ ((x%3=1 ∨ x%3=2) ∧ x^2%3=1) := by
  rw [sq,Int.mul_emod]
  have h : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> omega

theorem normalize_rep (B n x y z : ℤ) (h : B^2+6*B+12=12*n+form x y z) :
    ∃ a b c : ℤ, form x y z=form a b c ∧ (a+B)%3=0 ∧ a%2=b%2 ∧ B%2=c%2 := by
  have hm : (x+B)%3=0 ∨ (-x+B)%3=0 := by
    unfold form at h
    rcases mod3 B with h1|h1 <;> rcases mod3 x with h2|h2 <;> omega
  have hp : (x%2=y%2 ∧ B%2=z%2) ∨ (x%2=z%2 ∧ B%2=y%2) := by
    unfold form at h
    rcases mod4 B with h1|h1 <;> rcases mod4 x with h2|h2 <;>
      rcases mod4 y with h3|h3 <;> rcases mod4 z with h4|h4 <;> omega
  rcases hm with h1|h1 <;> rcases hp with h2|h2
  · exact ⟨x,y,z,rfl,h1,h2⟩
  · exact ⟨x,z,y,by unfold form; ring,h1,h2⟩
  · exact ⟨-x,y,z,by unfold form; ring,h1,by omega⟩
  exact ⟨-x,z,y,by unfold form; ring,h1,by omega⟩

private theorem small {B u : ℤ} (hb : 0 ≤ B) (h : u^2 ≤ B^2) : u ≤ B := by
  by_contra! hh
  nlinarith

theorem inverse_bounds (B x y z : ℤ) (hb : 0 ≤ B) (h : 7*form x y z ≤ B^2) :
    2*x+3*z ≤ B ∧ 2*x-3*z ≤ B ∧
    -x+3*y+3*z ≤ B ∧ -x+3*y-3*z ≤ B ∧ -x-3*y+3*z ≤ B ∧ -x-3*y-3*z ≤ B := by
  unfold form at h
  have aux (u v : ℤ) (he : u^2=y^2) (hf : v^2=z^2) :
      -x+3*u+3*v ≤ B := by
    apply small hb
    linarith [sq_nonneg (x+u),sq_nonneg (x+v),sq_nonneg (u-v)]
  refine ⟨small hb ?_,small hb ?_,aux y z rfl rfl,?_,?_,?_⟩
  · linarith [sq_nonneg (x-2*z),sq_nonneg y]
  · linarith [sq_nonneg (x+2*z),sq_nonneg y]
  · linarith [aux y (-z) rfl (by ring)]
  · linarith [aux (-y) z (by ring) rfl]
  linarith [aux (-y) (-z) (by ring) (by ring)]

theorem build_frame (B x y z : ℤ) (hb : 0 ≤ B) (hm : (x+B)%3=0)
    (hx : x%2=y%2) (hz : B%2=z%2) (h : 7*form x y z ≤ B^2) :
    ∃ f : Frame, (f.stepsCount:ℤ)=B ∧
      ((f.p+f.q:ℤ)-2*(f.l+f.h))=x ∧ (f.p:ℤ)-f.q=y ∧ (f.l:ℤ)-f.h=z := by
  have hs := inverse_bounds B x y z hb h
  let U := (2*B-x)/3
  let V := (B-2*x)/3
  have h1 : 3*U=2*B-x := by unfold U; omega
  have h2 : 3*V=B-2*x := by unfold V; omega
  let p := ((U+y)/2).toNat
  let q := ((U-y)/2).toNat
  let l := ((V+z)/2).toNat
  let t := ((V-z)/2).toNat
  have hp : 2*(p:ℤ)=U+y := by unfold p; omega
  have hq : 2*(q:ℤ)=U-y := by unfold q; omega
  have hl : 2*(l:ℤ)=V+z := by unfold l; omega
  have ht : 2*(t:ℤ)=V-z := by unfold t; omega
  refine ⟨⟨p,q,l,t,by omega,by omega,by omega,by omega⟩,?_⟩
  simp only [Frame.stepsCount]
  omega

theorem of_rep {n B : ℕ} {x y z : ℤ}
    (he : ((B:ℤ)+3)^2+3=12*n+form x y z)
    (hs : 7*form x y z ≤ (B:ℤ)^2) :
    ∃ f : Frame, f.realizes n B := by
  obtain ⟨a,b,c,h,h1,h2,h3⟩ := normalize_rep B n x y z (by linarith)
  rw [h] at he hs
  obtain ⟨f,hb,hx,hy,hz⟩ := build_frame B a b c (by positivity) h1 h2 h3 hs
  have hd := f.discriminant
  rw [hb,hx,hy,hz] at hd
  unfold form at he
  have hn : (f.centers.card:ℤ)=n := by linarith
  have ht := f.realizes_own
  rw [show f.centers.card=n by exact_mod_cast hn,show f.stepsCount=B by exact_mod_cast hb] at ht
  exact ⟨f,ht⟩

def firstFrame : Frame := ⟨12,13,10,3,by decide,by decide,by decide,by decide⟩

theorem first_count : firstFrame.centers.card=121 ∧ firstFrame.stepsCount=37 := by
  have h := firstFrame.count
  rw [firstFrame.centers_card]
  have ha : firstFrame.p=12 := rfl
  have hb : firstFrame.q=13 := rfl
  have hc : firstFrame.l=10 := rfl
  have hd : firstFrame.h=3 := rfl
  rw [ha,hb,hc,hd] at h
  exact ⟨by omega,rfl⟩

theorem first_realized : firstFrame.realizes 121 37 := by
  have ht := firstFrame.realizes_own
  rwa [first_count.1,first_count.2] at ht

theorem first_value : shoelace firstFrame.start firstFrame.rest/2 +
    perimeter (steps firstFrame.start firstFrame.rest)+π=74+203*√3+π := by
  rw [first_realized.2.2.2.2.2]
  norm_num [candidate,alpha]
  ring

theorem first_optimum (z : ℂ) (zs : List ℂ) (d : Drawing 121 (steps z zs)) :
    firstFrame.centers.card=121 ∧ separated firstFrame.centers ∧
    convexHull ℝ (↑firstFrame.centers : Set ℂ)=firstFrame.region ∧
    convexHull ℝ firstFrame.corners=firstFrame.region ∧
    shoelace firstFrame.start firstFrame.rest/2 +
      perimeter (steps firstFrame.start firstFrame.rest)+π=74+203*√3+π ∧
    74+203*√3+π ≤ shoelace z zs/2+perimeter (steps z zs)+π ∧
    (shoelace z zs/2+perimeter (steps z zs)+π=74+203*√3+π ↔ d.optimal 37) :=
  ⟨first_count.1,firstFrame.separation,firstFrame.hull.1,firstFrame.hull.2,
    first_value,coordinates_121 z zs d⟩

def gapFrame : Frame := ⟨7,9,7,6,by decide,by decide,by decide,by decide⟩

theorem gap_realized : gapFrame.realizes 31 19 := by
  have h := gapFrame.count
  have hp : gapFrame.p=7 := rfl
  have hq : gapFrame.q=9 := rfl
  have hl : gapFrame.l=7 := rfl
  have hh : gapFrame.h=6 := rfl
  rw [hp,hq,hl,hh] at h
  have ht := gapFrame.realizes_own
  rwa [gapFrame.centers_card,show gapFrame.lattice.card=31 by omega,
    show gapFrame.stepsCount=19 by rfl] at ht

theorem missing_step_31 (f : Frame) (h : f.centers.card=31) : f.stepsCount ≠ 18 := by
  intro hb
  have he := f.discriminant
  rw [h,hb] at he
  apply no_form ((f.p+f.q:ℤ)-2*(f.l+f.h)) ((f.p:ℤ)-f.q) ((f.l:ℤ)-f.h) 2 1
  unfold form
  norm_num at he ⊢
  linarith

end GroemerDisks.Plane
end

