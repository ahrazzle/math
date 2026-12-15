module
public import GroemerDisks.Limit

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Second stability window. A cap at two charges one unit of excess to
every occurrence of a long edge, including multiple long sides in a face. -/

def coeff2 (a : ℝ) := min (a^2/4) 2
def loss2 (p : Side) := (p.1^2/4 - coeff2 p.1)*cot p.2
def Face.Q2 (f : Face) := coeff2 f.a*cot f.x + coeff2 f.b*cot f.y + coeff2 f.c*cot f.z

theorem loss2_nonneg {ps : List Side} (h : EdgeGroups ps) : 0 ≤ (ps.map loss2).sum := by
  have hh (a : ℝ) : 0 ≤ a^2/4 - coeff2 a := sub_nonneg.mpr (min_le_left ..)
  induction h with
  | empty => simp
  | @border l x ps hx h _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (mul_nonneg (hh _) (by linarith [cot_ge hx h])) ih
  | @inner l x y ps hx hy h _ ih =>
    simp only [List.map_cons, List.sum_cons, loss2, ← add_assoc, ← mul_add]
    exact add_nonneg (mul_nonneg (hh _) (paired_cot hx hy h)) ih

private theorem count_long {s : ℝ} (h : 2*√2 ≤ s) : coeff2 s=2 :=
  min_eq_right (by nlinarith [rt2_bounds.1,rt2_sq])

theorem Face.big2 (f : Face) (hb : 2*√2 ≤ f.b) : √3+3*alpha ≤ f.Q2 := by
  have hc : cot f.z ≤ coeff2 f.c*cot f.z := by
    apply le_mul_of_one_le_left f.cz.le
    unfold coeff2
    exact le_min (by nlinarith [f.c2]) (by norm_num)
  have hp := cot_lower f.hz f.xpos f.ypos (by linarith [f.sum]) 1.5
  have hs : (1.3:ℝ) ≤ (2-1.5*cos f.z)/sin f.z := by
    rw [le_div_iff₀ f.sz]
    by_contra! hh
    have ht : (2:ℝ) < 1.3*sin f.z+1.5*cos f.z := by linarith
    have hk : 4 < (1.3*sin f.z+1.5*cos f.z)^2 := by nlinarith
    linarith [sin_sq_add_cos_sq f.z,sq_nonneg (1.3*cos f.z-1.5*sin f.z)]
  rw [Q2,count_long (hb.trans f.ba),count_long hb]
  unfold alpha
  linarith [rt3_bounds.1]

theorem Face.big1 (f : Face) (ha : 2*√2 ≤ f.a) : 2 ≤ f.Q2 := by
  have hl (v u : ℝ) (h : 2 ≤ v) (ht : 0 < cot u) : cot u ≤ coeff2 v*cot u :=
    le_mul_of_one_le_left ht.le (le_min (by nlinarith) (by norm_num))
  have hp := cot_lower f.xpos f.ypos f.hz f.sum 0
  rw [zero_mul,sub_zero] at hp
  have h : 2 ≤ 2/sin f.x := by rw [le_div_iff₀ f.sx]; linarith [sin_le_one f.x]
  rw [Q2,count_long ha]
  linarith [hl f.b f.y f.b2 f.cy,hl f.c f.z f.c2 f.cz]

theorem Face.small2 (f : Face) (ha : f.a < 2*√2) : √3 ≤ f.Q2 := by
  have h : f.a^2/4 < 2 := by nlinarith [f.a2,rt2_sq]
  have hb : f.b^2/4 < 2 := by nlinarith [f.ba,f.b2]
  have hc : f.c^2/4 < 2 := by nlinarith [f.cb,f.c2]
  have hx : f.x ≤ π/2 := by
    by_contra! he
    have hn := cos_nonpos_of_pi_div_two_le_of_le he.le (by linarith [f.xpi,pi_pos])
    have hk := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*f.b*f.c from mul_nonneg (by linarith [f.b2]) (by linarith [f.c2])) hn
    nlinarith [f.coslaw, f.c2, f.b2]
  unfold Q2 coeff2
  rw [min_eq_left h.le,min_eq_left hb.le,min_eq_left hc.le,f.uncapped_area]
  linarith [(f.shape_cost hx).2.1]

theorem Tile.flag2 (a : Tile) : √3+alpha*(flagged a.word:ℝ) ≤ a.f.Q2 := by
  rw [a.flag_total,Nat.cast_add,Nat.cast_add]
  by_cases hb : 2*√2 ≤ a.f.b
  · have hf (l : ℝ) : (flag l:ℝ) ≤ 1 := by unfold flag; split <;> norm_num
    have hi : (flag a.f.a:ℝ)+flag a.f.b+flag a.f.c ≤ 3 := by
      linarith [hf a.f.a,hf a.f.b,hf a.f.c]
    linarith [a.f.big2 hb,mul_le_mul_of_nonneg_left hi alpha_pos.le]
  have hc : ¬2*√2 ≤ a.f.c := fun h => hb (h.trans a.f.cb)
  simp only [flag,ite_eq_right hb,ite_eq_right hc,Nat.cast_zero,add_zero]
  split
  · rename_i ha
    rw [Nat.cast_one,alpha]; linarith [a.f.big1 ha]
  rw [Nat.cast_zero,mul_zero,add_zero]
  exact a.f.small2 (lt_of_not_ge (by assumption))

theorem flags2_bound (fs : List Tile) (h : Paired (faces fs)) :
    alpha*(flags fs:ℝ) ≤ spent (faces fs) := by
  obtain ⟨ps,hp,he⟩ := h
  have hl := loss2_nonneg hp
  rw [← (he.map loss2).sum_eq] at hl
  suffices hi : alpha*(flags fs:ℝ) + (((faces fs).flatMap Face.sides).map loss2).sum ≤
      spent (faces fs) by linarith
  clear hp he hl
  induction fs with
  | nil => simp [flags,spent,areaSum,faces]
  | cons a fs ih =>
    have hg : (a.f.sides.map loss2).sum = a.f.area-a.f.Q2 := by
      simp only [Face.sides,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,loss2,Face.Q2]
      linarith [a.f.uncapped_area]
    simp only [flags,spent,faces,List.map_cons,List.sum_cons,Nat.cast_add,areaSum,
      List.length_cons,Nat.cast_one,List.flatMap_cons,List.map_append,List.sum_append,hg] at ih ⊢
    linarith [a.flag2]

namespace Mesh
variable {n : ℕ} (m : Mesh n)

/-- Excess above the reference cost at the actual trimmed step count. -/
def over := m.A+m.P-candidate n m.b

theorem cost_flags :
    alpha*(flags m.tiles:ℝ)+(m.outline-2*m.b) ≤ m.over := by
  have heul : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,Mesh.b]
    exact_mod_cast m.euler
  have hi := flags2_bound _ m.paired
  have hj := m.cuts.account.1
  have hk := mul_nonneg (show 0 ≤ 2*(2-√3) by linarith [rt3_bounds.2])
    (debt_nonneg (exterior m.first m.rest))
  unfold spent alpha at hi
  unfold over A P candidate alpha
  linarith [congrArg (fun x => x*√3) heul]

theorem no_long (h : m.over < 2*alpha) :
    (∀ r ∈ m.first::m.rest, r.len < 2*√2) ∧
    (∀ f ∈ faces m.tiles, f.a < 2*√2) := by
  have hs := m.cost_flags
  have hp : 2*(m.b:ℝ) ≤ m.outline := (border_min m.paved.lengths).1
  have h2 : ∀ r ∈ m.first::m.rest, r.len < 2*√2 := by
    intro a ha
    have hb : m.outline < 2*(m.b:ℝ)+2*alpha := by
      linarith [mul_nonneg alpha_pos.le (Nat.cast_nonneg (α:=ℝ) (flags m.tiles))]
    unfold outline b at hb
    have hh := m.paved.lengths
    generalize m.first::m.rest=w at ha hb hh
    obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
    have hl := (border_min (w:=u) (fun b ht => hh b (List.mem_append_left _ ht))).1
    have hr := (border_min (w:=v) (fun b ht =>
      hh b (List.mem_append_right _ (List.mem_cons_of_mem _ ht)))).1
    simp only [alpha,border,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
      List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one] at hl hr hb
    linarith [rt2_bounds.1,rt3_bounds.1]
  have hs0 : flagged (m.first::m.rest)=0 := by
    unfold flagged
    apply List.sum_eq_zero
    intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    exact ite_eq_right (not_le.mpr (h2 a ha))
  have hv := m.paved.flag_parity
  rw [hs0] at hv
  have h3 : (flags m.tiles:ℝ) < 2 := by
    apply lt_of_mul_lt_mul_left _ alpha_pos.le
    linarith
  have h4 : flags m.tiles < 2 := by exact_mod_cast h3
  have hz : flags m.tiles = 0 := by omega
  refine ⟨h2,?_⟩
  intro f hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  exact flags_zero hz a ha

def OrdinaryStar := m.r=1 → m.b+1=threshold n → 3*alpha ≤ m.over

theorem second_window (hn : 2 ≤ n) (ho : ¬Exceptional n (threshold n))
    (hx : Exceptional n (threshold n+1)) (hs : m.OrdinaryStar)
    (h : m.excess < 2*alpha) :
    m.b=threshold n ∧ m.error < 1 ∧
    (∀ r ∈ m.first::m.rest, r.len < 2*√2) ∧
    (∀ f ∈ faces m.tiles, f.a < 2*√2) := by
  rw [excess,bestSteps,ite_eq_right ho] at h
  have hk : threshold n ≤ m.b+m.r := floor_bound (threshold_bounds hn).1
    (isoperimetric (peel_bounds m.peels).1)
  have hd : (m.b:ℝ)+2*m.error < (threshold n:ℝ)+2 := by
    apply lt_of_mul_lt_mul_left _ alpha_pos.le
    have hi := m.basic.1
    unfold candidate at hi h
    linarith
  have hr := m.error_lower
  have hi : m.b+2*m.r < threshold n+2 := by
    have hh : (m.b:ℝ)+2*(m.r:ℝ) < (threshold n:ℝ)+2 := by linarith
    exact_mod_cast hh
  have hl : threshold n ≤ m.b := by
    by_contra! hh
    have ht := hs (by omega) (by omega)
    rw [show threshold n=m.b+1 by omega] at h
    simp only [over,candidate,Nat.cast_add,Nat.cast_one] at ht h
    linarith
  have he : m.error < 1 := by
    have hl' : (threshold n:ℝ) ≤ m.b := by exact_mod_cast hl
    linarith
  have hb : m.b=threshold n := by
    by_contra hh
    have hn1 : ¬Exceptional n m.b := (repr_bound m.euler (round_small m.paved he)).2
    rw [show m.b=threshold n+1 by omega] at hn1
    exact hn1 hx
  exact ⟨hb,he,m.no_long (by rwa [over,hb])⟩
end Mesh

end GroemerDisks
end

