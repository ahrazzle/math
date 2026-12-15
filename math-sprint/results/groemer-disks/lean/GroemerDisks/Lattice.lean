module
public import GroemerDisks.Coordinates
public import Mathlib.Data.Finset.Prod

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Attainment by an explicit lattice polygon. Cut l and h steps off
opposite corners of an axial p by q rectangle. Zero sides are allowed. -/

structure Frame where
  p : ℕ
  q : ℕ
  l : ℕ
  h : ℕ
  lp : l ≤ p
  lq : l ≤ q
  hp : h ≤ p
  hq : h ≤ q

open Finset

def wedge (l : ℕ) : Finset (ℕ × ℕ) :=
  ((range l) ×ˢ (range l)).filter (fun a => a.1+a.2 < l)

theorem mem_wedge {x : ℕ × ℕ} {l : ℕ} :
    x ∈ wedge l ↔ x.1+x.2 < l := by
  simp [wedge]
  omega

theorem wedge_card (l : ℕ) : 2*(wedge l).card=l*(l+1) := by
  induction l with
  | zero => simp [wedge]
  | succ l ih =>
    let line := (range (l+1)).image (fun i => (i,l-i))
    have hm (a : ℕ × ℕ) : a ∈ line ↔ a.1+a.2=l := by
      rcases a with ⟨x,y⟩
      simp [line]
      omega
    have h : wedge (l+1) = wedge l ∪ line := by
      ext a
      rw [mem_wedge,mem_union,mem_wedge,hm]
      omega
    have hd : Disjoint (wedge l) line := by
      apply disjoint_left.mpr
      intro a ha he
      rw [mem_wedge] at ha
      rw [hm] at he
      omega
    have hc : line.card=l+1 := by
      unfold line
      rw [card_image_of_injective _ (by intro i j hi; exact (Prod.mk.inj hi).1),card_range]
    rw [h,card_union_of_disjoint hd,hc]
    linarith

namespace Frame
variable (f : Frame)

def box := range (f.p+1) ×ˢ range (f.q+1)
def reflect (u : ℕ × ℕ) := (f.p-u.1,f.q-u.2)
def top := (wedge f.h).image f.reflect
def lattice := f.box \ (wedge f.l ∪ f.top)
def stepsCount := 2*(f.p+f.q) - (f.l+f.h)

theorem top_test (a : ℕ × ℕ) :
    a ∈ f.top ↔ a.1 ≤ f.p ∧ a.2 ≤ f.q ∧ f.p+f.q < a.1+a.2+f.h := by
  have hp := f.hp
  have hq := f.hq
  rw [top,mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,ha,rfl⟩
    rw [mem_wedge] at ha
    simp only [reflect] at *
    omega
  intro h
  refine ⟨f.reflect a,mem_wedge.mpr ?_,?_⟩
  · simp only [reflect]; omega
  rw [Prod.ext_iff]
  simp only [reflect]
  omega

theorem membership (a : ℕ × ℕ) :
    a ∈ f.lattice ↔ a.1 ≤ f.p ∧ a.2 ≤ f.q ∧ f.l ≤ a.1+a.2 ∧
      a.1+a.2+f.h ≤ f.p+f.q := by
  rw [lattice,mem_sdiff,mem_union,mem_wedge,top_test,box,mem_product,mem_range,mem_range]
  omega

theorem count :
    2*f.lattice.card + f.l*(f.l+1)+f.h*(f.h+1)=2*(f.p+1)*(f.q+1) := by
  have hp := f.hp
  have hq := f.hq
  have hl := f.lp
  have hk := f.lq
  have he : wedge f.l ∪ f.top ⊆ f.box := by
    intro a ha
    rw [mem_union,mem_wedge,top_test] at ha
    rw [box,mem_product,mem_range,mem_range]
    omega
  have hd : Disjoint (wedge f.l) f.top := by
    apply disjoint_left.mpr
    intro a ha ht
    rw [mem_wedge] at ha
    rw [top_test] at ht
    omega
  have hc : f.top.card=(wedge f.h).card := by
    apply card_image_iff.mpr
    intro a ha b hb h
    have h1 := mem_wedge.mp ha
    have h2 := mem_wedge.mp hb
    rw [reflect,reflect,Prod.mk.injEq] at h
    rw [Prod.ext_iff]
    omega
  have hh := card_sdiff_add_card_eq_card he
  rw [card_union_of_disjoint hd,hc,show f.box.card=(f.p+1)*(f.q+1) by simp [box]] at hh
  unfold lattice
  linarith [wedge_card f.l,wedge_card f.h]

theorem edge_count : (f.stepsCount:ℝ)=2*((f.p:ℝ)+f.q)-(f.l+f.h:ℝ) := by
  unfold stepsCount
  rw [Nat.cast_sub (by have := f.lp; have := f.hq; omega)]
  push_cast
  ring

end Frame

def pt (x y : ℝ) : ℂ := ⟨2*x+y, √3*y⟩
def site (a : ℕ × ℕ) := pt a.1 a.2
def Frame.centers (f : Frame) := f.lattice.image site

theorem metric (x y u v : ℝ) :
    dist (pt x y) (pt u v)^2=4*((x-u)^2+(x-u)*(y-v)+(y-v)^2) := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp only [pt,Complex.sub_re,Complex.sub_im]
  linear_combination (y-v)^2 * rt3_sq

theorem integral_norm {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : 1 ≤ a^2 + a*b + b^2 := by
  have hh : 0 < a^2 ∨ 0 < b^2 := h.imp (sq_pos_of_ne_zero ·) (sq_pos_of_ne_zero ·)
  have hs : 0 < a^2 + a*b + b^2 := by
    rcases hh with h1|h1 <;> nlinarith [sq_nonneg (a+b)]
  omega

theorem spaced {a b : ℕ × ℕ} (h : a ≠ b) : 2 ≤ dist (site a) (site b) := by
  have ha : (a.1:ℤ)-b.1 ≠ 0 ∨ (a.2:ℤ)-b.2 ≠ 0 := by
    rw [Ne,Prod.ext_iff] at h
    omega
  have ht := integral_norm ha
  have hs : (1:ℝ) ≤ ((a.1:ℝ)-b.1)^2 + ((a.1:ℝ)-b.1)*((a.2:ℝ)-b.2) +
      ((a.2:ℝ)-b.2)^2 := by
    have hh := (Int.cast_le (R:=ℝ)).mpr ht
    push_cast at hh
    exact hh
  have hl := metric a.1 a.2 b.1 b.2
  unfold site
  nlinarith [dist_nonneg (x:=pt a.1 a.2) (y:=pt b.1 b.2)]

theorem site_inj : Function.Injective site := by
  intro a b h
  by_contra hh
  have ht := spaced hh
  rw [h,dist_self] at ht
  norm_num at ht

theorem Frame.centers_card (f : Frame) : f.centers.card=f.lattice.card :=
  card_image_of_injective _ site_inj

def separated (s : Finset ℂ) := ∀ a ∈ s, ∀ b ∈ s, a ≠ b → 2 ≤ dist a b

theorem Frame.separation (f : Frame) : separated f.centers := by
  intro a ha b hb h
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact spaced (fun he => h (congrArg site he))

end GroemerDisks.Plane
end

