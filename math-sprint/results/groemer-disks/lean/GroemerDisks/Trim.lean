module
public import GroemerDisks.Outline

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Strip an obtuse boundary face. Keep the adjacent edges, including
both occurrences if an edge becomes a bridge. Turns are in units π/3. -/

def Face.stretch (f : Face) := f.b+f.c-f.a

theorem Face.detour (f : Face) (hx : π/2 ≤ f.x) :
    f.stretch ≤ 10/7*(f.area-f.stretch) := by
  have hc := cos_nonpos_of_pi_div_two_le_of_le hx (by linarith [f.xpi,pi_pos])
  have hb : 4 ≤ f.b*f.c := by nlinarith [f.b2,f.c2]
  have hh := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ f.b*f.c) hc
  have ha : 2.8 < f.a := by nlinarith [f.coslaw,f.b2,f.c2,f.a2]
  have hz : 1+cos f.x ≤ sin f.x := by
    by_contra! h
    have hu := mul_pos (sub_pos.mpr h)
      (show 0 < 1+cos f.x+sin f.x by linarith [f.sx])
    nlinarith [sin_sq_add_cos_sq f.x]
  have he : f.stretch ≤ 5/17*(f.b*f.c*sin f.x) := by
    rcases le_total f.stretch 0 with h|h
    · exact h.trans (mul_nonneg (by norm_num) (mul_nonneg (by linarith) f.sx.le))
    have hl := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ f.b*f.c)
    have hm := mul_le_mul_of_nonneg_left (show 6.8 ≤ f.a+f.b+f.c by
      linarith [f.b2,f.c2]) h
    unfold stretch at *
    linarith [f.coslaw]
  unfold area
  linarith

theorem Face.trim_cost (f : Face) (hx : π/2 ≤ f.x) :
    β*(π-f.x) < f.area-f.stretch := by
  have he := f.detour hx
  unfold area at he
  have hb : 4 ≤ f.b*f.c := by nlinarith [f.b2,f.c2]
  have hsin := Real.mul_le_sin (x:=π-f.x) (by linarith [f.xpi]) (by linarith)
  rw [sin_pi_sub] at hsin
  have ht : β < 14/17*(2/π) := by
    unfold β
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right pi_pos]
    linarith [rt3_bounds.1]
  have hh' := mul_lt_mul_of_pos_right ht (sub_pos.mpr f.xpi)
  unfold area
  linarith [mul_le_mul_of_nonneg_right hb f.sx.le]

def stretchSum (fs : List Face) := (fs.map Face.stretch).sum

/-- The two old turns grow by the base angles and the new turn is X - π.
Permutations allow the next pair of adjacent turns to be brought to the front. -/
inductive Cuts : List Face → List ℝ → Prop
  | start (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) : Cuts [] l
  | step {fs x y l} (f : Face) (h : π/2 ≤ f.x) : Cuts fs (x::y::l) →
      Cuts (f::fs) ((x+scale*f.y)::(y+scale*f.z)::(scale*(f.x-π))::l)
  | perm {fs l k} : Cuts fs l → l.Perm k → Cuts fs k

theorem debt_nonneg (l : List ℝ) : 0 ≤ debt l := by
  induction l with
  | nil => simp [debt]
  | cons a l ih =>
    simp only [debt,List.map_cons,List.sum_cons] at *
    exact add_nonneg (le_max_left ..) ih

theorem Cuts.account {fs l} (h : Cuts fs l) :
    2*(2-√3)*debt l ≤ areaSum fs - stretchSum fs ∧
    (areaSum fs - stretchSum fs ≤ 2*(2-√3)*debt l → fs=[]) := by
  induction h with
  | start l h =>
    have hz : debt l = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact max_eq_left (by linarith [h a ha])
    simp [hz,areaSum,stretchSum]
  | @perm fs l k _ hp ih =>
    unfold debt at *
    rw [← (hp.map (fun x => max 0 (-x))).sum_eq]
    exact ih
  | @step fs x y l f hx _ ih =>
    have ht : debt ((x+scale*f.y)::(y+scale*f.z)::(scale*(f.x-π))::l) ≤
        debt (x::y::l)+scale*(π-f.x) := by
      have hd (a b : ℝ) (h : 0 < b) : max 0 (-(a+scale*b)) ≤ max 0 (-a) := by
        exact max_le_max le_rfl (by linarith [mul_pos scale_pos h])
      have hh : max 0 (-(scale*(f.x-π))) = -(scale*(f.x-π)) :=
        max_eq_right (by linarith [mul_pos scale_pos (sub_pos.mpr f.xpi)])
      simp only [debt,List.map_cons,List.sum_cons,hh]
      linarith [hd x f.y f.ypos,hd y f.z f.hz]
    have hh := mul_le_mul_of_nonneg_left ht (by linarith [rt3_bounds.2] :
      0 ≤ 2*(2-√3))
    have hn := f.trim_cost hx
    rw [← rate] at hn
    simp only [areaSum,stretchSum,List.map_cons,List.sum_cons] at ih ⊢
    have h1 := ih.1
    constructor
    · linarith
    intro he
    exfalso
    linarith

theorem Cuts.detour {fs l} (h : Cuts fs l) :
    stretchSum fs ≤ 10/7*(areaSum fs - stretchSum fs) := by
  induction h with
  | start => simp [stretchSum,areaSum]
  | perm _ _ ih => exact ih
  | step f he _ ih =>
    simp only [areaSum,stretchSum,List.map_cons,List.sum_cons] at ih ⊢
    linarith [f.detour he]

theorem face_slack {fs : List Face} (h : Paired fs)
    (ht : areaSum fs ≤ (fs.length:ℝ)*√3 + β * errSum fs) :
    ∀ a ∈ fs, a.Equi ∨ a.RightIso := by
  obtain ⟨ps,hp,hm⟩ := h
  have hl := total_loss hp
  rw [← (hm.map loss).sum_eq] at hl
  let slack (f : Face) := f.Q - (√3+β*f.dev)
  have iden (gs : List Face) :
      (gs.map slack).sum + ((gs.flatMap Face.sides).map loss).sum =
      areaSum gs - ((gs.length:ℝ)*√3+β*errSum gs) := by
    induction gs with
    | nil => simp [areaSum,errSum]
    | cons a gs ih =>
      have hg : (a.sides.map loss).sum = a.area - a.Q := by
        simp only [Face.sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,loss,Face.Q]
        linarith [a.uncapped_area]
      simp only [areaSum,errSum,List.map_cons,List.sum_cons,List.flatMap_cons,
        List.map_append,List.sum_append,hg,List.length_cons,Nat.cast_add,Nat.cast_one] at ih ⊢
      dsimp only [slack]
      linarith
  have h0 (gs : List Face) : 0 ≤ (gs.map slack).sum := by
    induction gs with
    | nil => simp
    | cons a gs ih =>
      rw [List.map_cons,List.sum_cons]
      exact add_nonneg (sub_nonneg.mpr a.local_bound.1) ih
  intro a ha
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  have he := iden (u++a::v)
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at he
  apply a.local_bound.2
  have hu := h0 u
  have hv := h0 v
  change (List.map slack u).sum+(a.Q-(√3+β*a.dev)+(List.map slack v).sum)+_=_ at he
  linarith

end GroemerDisks
end

