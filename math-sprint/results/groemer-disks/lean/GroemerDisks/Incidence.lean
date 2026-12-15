module
public import GroemerDisks.Triangle
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
noncomputable section
namespace GroemerDisks

set_option maxHeartbeats 1500000
open Real Set

/-! Incidence certificates. A side stores its length and opposite angle.
A permutation checks that each of the three side occurrences of every face
is used once in the edge grouping. Bridges have no face occurrences. -/

abbrev Side := ℝ × ℝ
def loss (p : Side) := (p.1^2/4 - coeff p.1) * cot p.2
def Face.sides (f : Face) : List Side := [(f.a,f.x),(f.b,f.y),(f.c,f.z)]
def areaSum (fs : List Face) := (fs.map Face.area).sum
def errSum (fs : List Face) := (fs.map Face.dev).sum

inductive EdgeGroups : List Side → Prop
  | empty : EdgeGroups []
  | border {l x : ℝ} {ps} : 0 < x → x ≤ π/2 → EdgeGroups ps → EdgeGroups ((l,x)::ps)
  | inner {l x y : ℝ} {ps} : 0 < x → 0 < y → x+y ≤ π →
      EdgeGroups ps → EdgeGroups ((l,x)::(l,y)::ps)

def Paired (fs : List Face) : Prop := ∃ ps, EdgeGroups ps ∧ (fs.flatMap Face.sides).Perm ps

theorem paired_cot {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x+y ≤ π) :
    0 ≤ cot x + cot y := by
  have sx := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have sy := sin_pos_of_pos_of_lt_pi hy (by linarith)
  rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,div_add_div _ _ sx.ne' sy.ne']
  apply div_nonneg _ (mul_pos sx sy).le
  have ht := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ x+y) h
  rw [sin_add] at ht
  linarith

theorem total_loss {ps : List Side} (h : EdgeGroups ps) : 0 ≤ (ps.map loss).sum := by
  have hh (a : ℝ) : 0 ≤ a^2/4 - coeff a := sub_nonneg.mpr (min_le_left ..)
  induction h with
  | empty => simp
  | @border l x ps hx h _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (mul_nonneg (hh _) (by linarith [cot_ge hx h])) ih
  | @inner l x y ps hx hy h _ ih =>
    simp only [List.map_cons, List.sum_cons, loss, ← add_assoc, ← mul_add]
    exact add_nonneg (mul_nonneg (hh _) (paired_cot hx hy h)) ih

theorem grouped_area {fs : List Face} (h : Paired fs) :
    (fs.length : ℝ)*√3 + β * errSum fs ≤ areaSum fs := by
  obtain ⟨ps,hp,hm⟩ := h
  have hl := total_loss hp
  rw [← (hm.map loss).sum_eq] at hl
  suffices hs : (fs.length : ℝ)*√3 + β*errSum fs + ((fs.flatMap Face.sides).map loss).sum
      ≤ areaSum fs by linarith
  clear hp hl hm ps
  induction fs with
  | nil => simp [errSum,areaSum]
  | cons f fs ih =>
    have hg : (f.sides.map loss).sum = f.area - f.Q := by
      simp only [Face.sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,loss,Face.Q]
      linarith [f.uncapped_area]
    unfold errSum areaSum at *
    simp only [List.flatMap_cons,List.map_append,List.sum_append,hg,List.length_cons,
      List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith [f.local_bound.1]

/-- Flags select the interior corners of a triangle removed in a peeling.
The rule allows all eight masks, including the zero-cost constant masks. -/
structure Mark where
  f : Face
  p : Bool
  q : Bool
  r : Bool

def Mark.ang (u : Mark) := (if u.p then u.f.x else 0) +
    (if u.q then u.f.y else 0) + (if u.r then u.f.z else 0)
def Mark.count (u : Mark) : ℕ := u.p.toNat + u.q.toNat + u.r.toNat

theorem marked (u : Mark) : |u.ang - u.count * (π/3)| ≤ u.f.dev := by
  rcases u with ⟨f,p,q,r⟩
  have hu : f.x-π/3 ≤ f.dev := le_max_left _ _
  have hl : π/3-f.z ≤ f.dev := le_max_right _ _
  have hs := f.sum
  have hxy := f.xy
  have hyz := f.yz
  cases p <;> cases q <;> cases r <;> norm_num [Mark.ang,Mark.count,abs_le] <;>
    (try constructor) <;> linarith

def turns (ms : List Mark) := (ms.map Mark.ang).sum
def degree (ms : List Mark) := (ms.map Mark.count).sum

theorem layer_error (ms : List Mark) :
    |turns ms - degree ms * (π/3)| ≤ errSum (ms.map Mark.f) := by
  induction ms with
  | nil => simp [turns,degree,errSum]
  | cons u ms ih =>
    have hh := abs_add_le (u.ang-u.count*(π/3)) (turns ms-degree ms*(π/3))
    have hu := marked u
    unfold turns degree errSum at *
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [show u.ang + (List.map Mark.ang ms).sum -
        (↑u.count + ↑(List.map Mark.count ms).sum)*(π/3) =
        u.ang-u.count*(π/3) + ((List.map Mark.ang ms).sum-↑(List.map Mark.count ms).sum*(π/3))
        by ring]
    exact hh.trans (add_le_add hu ih)

def posCurv (m t : ℕ) (ms : List Mark) := 6*m - (3*t + degree ms)

/-- Join child components with three virtual boundary steps per extra component.
Interior vertices supply a full turn. Each still enclosed triangle supplies π.
The last inequality follows from the plane graph edge counts in Lemma 4. -/
inductive Peels : ℕ → ℕ → ℕ → List Face → Prop
  | point : Peels 1 0 0 []
  | outside {s b : ℕ} {fs} : s ≤ b → Peels s b 0 fs
  | join {n m b c r t : ℕ} {fs gs} : Peels n b r fs → Peels m c t gs →
      Peels (n+m) (b+c+3) (r+t) (fs++gs)
  | peel {m c r s b : ℕ} {gs} (ms : List Mark) : Peels m c r gs → s ≤ b →
      turns ms + (gs.length : ℝ)*π = 2*π*m → c+6 ≤ b+posCurv m gs.length ms →
      Peels (s+m) b (posCurv m gs.length ms+r) (ms.map Mark.f++gs)

theorem err_nonneg (fs : List Face) : 0 ≤ errSum fs := by
  induction fs with
  | nil => simp [errSum]
  | cons f fs ih =>
    unfold errSum at *
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg ((sub_nonneg.mpr f.xbig).trans (le_max_left ..)) ih

theorem peel_bounds {n b r : ℕ} {fs} (h : Peels n b r fs) :
    Layers n b r ∧ (r : ℝ)*(π/3) ≤ errSum fs := by
  induction h with
  | point => exact ⟨.point, by simp [errSum]⟩
  | outside h => exact ⟨.outside _ _ h,by simpa using err_nonneg _⟩
  | join _ _ ih jh =>
    refine ⟨.join ih.1 jh.1, ?_⟩
    rw [Nat.cast_add,add_mul,errSum,List.map_append,List.sum_append]
    exact add_le_add ih.2 jh.2
  | @peel m c r s b gs ms _ hs ht hp ih =>
    refine ⟨.peel ih.1 hs hp,?_⟩
    rw [Nat.cast_add,add_mul,errSum,List.map_append,List.sum_append]
    apply add_le_add _ ih.2
    change ↑(posCurv m gs.length ms)*(π/3) ≤ errSum (ms.map Mark.f)
    unfold posCurv
    rcases le_total (3*gs.length+degree ms) (6*m) with h|h
    · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
      norm_num
      linarith [(le_abs_self _).trans (layer_error ms)]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_mul]
    exact err_nonneg _

/-- Area and sharp count bound from a trimmed incidence certificate. -/
theorem mesh_bound {n b r : ℕ} {fs : List Face} (h : Peels n b r fs)
    (pairing : Paired fs) (euler : fs.length + b + 2 = 2*n) :
    12*n ≤ (b+r+3)^2+3 ∧
    2*√3*(n-1:ℝ)+(2-√3)*((b:ℝ)+2*r) ≤ areaSum fs + 2*b := by
  obtain ⟨h1,h2⟩ := peel_bounds h
  refine ⟨isoperimetric h1,?_⟩
  have he : (fs.length : ℝ)+b+2 = 2*n := by exact_mod_cast euler
  have ht := mul_le_mul_of_nonneg_left h2 (by linarith [beta_bounds.1] : 0 ≤ β)
  linarith [grouped_area pairing, congrArg (fun x => x * (r:ℝ)) beta_pi,
    congrArg (fun x => x * √3) he]

end GroemerDisks
end

