module
public import HexagonForms.Forms
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp

/-! Count the two fibers over a fixed form, including its proper automorphisms. -/
@[expose] public section
namespace HexagonForms

set_option maxHeartbeats 3000000

abbrev Units := {u : Q // norm u = 1}
abbrev Frames (r : T) (f : Form) :=
  {b : Q × Q // right (wedge b.1 b.2) = r ∧ shape b.1 b.2 = f}
def other {r : T} {f : Form} (b : Frames r f) := left (wedge b.val.1 b.val.2)
abbrev Targets (r : T) (f : Form) := {s : T // ∃ b : Frames r f, other b = s}

@[ext] structure Matrix where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

abbrev Aut (f : Form) :=
  {m : Matrix // m.a*m.d-m.b*m.c=1 ∧ change f m.a m.b m.c m.d = f}

private def us : Finset Q :=
  {⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨-1,1,0,0⟩,⟨-1,0,0,0⟩,⟨0,-1,0,0⟩,⟨1,-1,0,0⟩,
   ⟨0,0,1,0⟩,⟨0,0,0,1⟩,⟨0,0,-1,1⟩,⟨0,0,-1,0⟩,⟨0,0,0,-1⟩,⟨0,0,1,-1⟩}

private theorem bounded (x : ℤ) (h : 3*x^2 ≤ 4) : -1 ≤ x ∧ x ≤ 1 := by
  constructor <;> by_contra e
  · have : x ≤ -2 := by omega
    nlinarith
  · have : 2 ≤ x := by omega
    nlinarith

private theorem members (p : Q) : norm p = 1 ↔ p ∈ us := by
  constructor
  · intro h
    have eq := pos_id p
    rw [h] at eq
    have hx := bounded p.x (by nlinarith only [eq,sq_nonneg (2*p.y+p.x), sq_nonneg (2*p.u+p.v),sq_nonneg p.v])
    have hy := bounded p.y (by nlinarith only [eq,sq_nonneg (2*p.x+p.y), sq_nonneg (2*p.u+p.v),sq_nonneg p.v])
    have hu := bounded p.u (by nlinarith only [eq,sq_nonneg (2*p.v+p.u), sq_nonneg (2*p.x+p.y),sq_nonneg p.y])
    have hv := bounded p.v (by nlinarith only [eq,sq_nonneg (2*p.u+p.v), sq_nonneg (2*p.x+p.y),sq_nonneg p.y])
    obtain ⟨x,y,u,v⟩ := p
    dsimp at hx hy hu hv
    obtain ⟨_,_⟩ := hx
    obtain ⟨_,_⟩ := hy
    obtain ⟨_,_⟩ := hu
    obtain ⟨_,_⟩ := hv
    interval_cases x <;> interval_cases y <;> interval_cases u <;> interval_cases v <;>
      first | decide | exfalso; revert h; decide
  · intro e
    simp only [us, Finset.mem_insert, Finset.mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem units_card : Nat.card Units = 12 := by
  have he : Units = ↥us := by
    change {q : Q // norm q = 1} = {q : Q // q ∈ us}
    simp_rw [members]
  rw [he,Nat.card_eq_fintype_card,Fintype.card_coe]
  decide

private theorem cancel {p u v : Q} (hp : 0 < norm p) (e : u*p=v*p) : u=v := by
  have h := congrArg (fun x => x * bar p) e
  simp only [assoc,norm_right,cent] at h
  ext <;> apply mul_left_cancel₀ hp.ne'
  · simpa [sc] using congrArg Q.x h
  · simpa [sc] using congrArg Q.y h
  · simpa [sc] using congrArg Q.u h
  · simpa [sc] using congrArg Q.v h

theorem frame_card {r : T} (pr : Prim r) (pos : 0 < size r) {f : Form}
    (hf : valid (size r) f) : Nat.card (Frames r f) = 12 := by
  obtain ⟨p,q,h1,h2⟩ := form_exists r pr f hf
  let F : Units → Frames r f := fun u =>
    ⟨(u.val*p,u.val*q), (right_fixed p q u.val u.property).trans h1,
      (unit_shape p q u.val u.property).trans h2⟩
  have hb : Function.Bijective F := by
    constructor
    · intro u v e
      have h : u.val*p = v.val*p := congrArg (fun b : Frames r f => b.val.1) e
      exact Subtype.ext (cancel (valid_shape (by rwa [h1] : 0 < size (right (wedge p q)))).1 h)
    · rintro ⟨⟨x,y⟩,hx,hy⟩
      obtain ⟨u,hu,he,he'⟩ := match_frames (by rwa [h1]) (by rwa [h1])
        (h1.trans hx.symm) (h2.trans hy.symm)
      exact ⟨⟨u,hu⟩,Subtype.ext (Prod.ext he.symm he'.symm)⟩
  rw [← Nat.card_eq_of_bijective F hb,units_card]

private theorem linear_unique {p q : Q} (pr : Prim (right (wedge p q)))
    {a b c d : ℤ} (h : lin p q a b = lin p q c d) : a=c ∧ b=d := by
  obtain ⟨f,hf⟩ := pr
  have le (i j : ℤ) : coeff f (lin p q i j) q = i*coeff f p q := by
    rw [lin_scale]; dsimp [coeff,eval,right,wedge]; ring
  have ri (i j : ℤ) : coeff f p (lin p q i j) = j*coeff f p q := by
    rw [lin_scale]; dsimp [coeff,eval,right,wedge]; ring
  change coeff f p q = 1 at hf
  have h₁ := le a b
  have h₂ := ri a b
  rw [h,le,hf,mul_one,mul_one] at h₁
  rw [h,ri,hf,mul_one,mul_one] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

def proj {r : T} {f : Form} (b : Frames r f) : Targets r f := ⟨other b,b,rfl⟩

private def rebase {r : T} {f : Form} (b : Frames r f) (m : Aut f) : Frames r f :=
  ⟨(lin b.val.1 b.val.2 m.val.a m.val.b,lin b.val.1 b.val.2 m.val.c m.val.d),
    by dsimp; rw [change_one _ _ m.property.1, b.property.1],
    by dsimp; rw [gram,b.property.2,m.property.2]⟩

theorem fiber_card {r : T} {f : Form} (pr : Prim r) (s : Targets r f) :
    Nat.card {b : Frames r f // proj b = s} = Nat.card (Aut f) := by
  obtain ⟨b,hb⟩ := s.property
  let F : Aut f → {x : Frames r f // proj x = s} := fun m =>
    ⟨rebase b m, Subtype.ext (by
      change left (wedge (lin _ _ _ _) (lin _ _ _ _)) = _
      rw [change_one _ _ m.property.1]; exact hb)⟩
  have hpr : Prim (right (wedge b.val.1 b.val.2)) := by rw [b.property.1]; exact pr
  have bij : Function.Bijective F := by
    constructor
    · intro i j e
      have h : rebase b i = rebase b j := congrArg Subtype.val e
      have u := linear_unique hpr (a := i.val.a) (b := i.val.b) (c := j.val.a) (d := j.val.b)
        (congrArg (fun w : Frames r f => w.val.1) h)
      have v := linear_unique hpr (a := i.val.c) (b := i.val.d) (c := j.val.c) (d := j.val.d)
        (congrArg (fun w : Frames r f => w.val.2) h)
      exact Subtype.ext (Matrix.ext u.1 u.2 v.1 v.2)
    · rintro ⟨x,hx⟩
      have e : other b = other x := hb.trans (congrArg Subtype.val hx).symm
      have he := inject (b.property.1.trans x.property.1.symm) e
      obtain ⟨a,k,c,d,hd,h1,h2⟩ := coordinates hpr he
      have eq := gram b.val.1 b.val.2 a k c d
      rw [h1,h2,x.property.2,b.property.2] at eq
      exact ⟨⟨⟨a,k,c,d⟩,hd,eq.symm⟩,Subtype.ext (Subtype.ext (Prod.ext h1 h2))⟩
  exact (Nat.card_eq_of_bijective F bij).symm

theorem mass {r : T} (pr : Prim r) (pos : 0 < size r) {f : Form}
    (hf : valid (size r) f) : Nat.card (Targets r f) * Nat.card (Aut f) = 12 := by
  classical
  have hc := frame_card pr pos hf
  have : Finite (Frames r f) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (Targets r f) := Finite.of_surjective proj (by
    intro s
    obtain ⟨b,hb⟩ := s.property
    exact ⟨b,Subtype.ext hb⟩)
  let := Fintype.ofFinite (Targets r f)
  have ht := (Nat.card_congr (Equiv.sigmaFiberEquiv (@proj r f))).trans hc
  rw [Nat.card_sigma] at ht
  simp_rw [fiber_card pr] at ht
  simpa [Nat.card_eq_fintype_card] using ht

end HexagonForms
