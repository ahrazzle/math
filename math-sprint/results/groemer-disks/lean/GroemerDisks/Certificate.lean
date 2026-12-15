module
public import GroemerDisks.Trim
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Certificate form of the disk theorem. A certificate records local
incidence, turn and area data. It does not request any lattice coordinates
or arithmetic condition on the shape from its producer. -/

def alpha : ℝ := 2-√3
theorem alpha_pos : 0 < alpha := sub_pos.mpr (by linarith [rt3_bounds.2])

structure Mesh (n : ℕ) where
  tiles : List Tile
  removed : List Face
  first : Ray
  rest : List Ray
  r : ℕ
  paved : Paved tiles (first::rest)
  cuts : Cuts removed (exterior first rest)
  paired : Paired (faces tiles)
  peels : Peels n (first::rest).length r (faces tiles)
  euler : tiles.length + (first::rest).length + 2 = 2*n

def candidate (n p : ℕ) : ℝ := 2*√3*((n:ℝ)-1)+alpha*p
def Exceptional (n L : ℕ) : Prop :=
  ∃ j m : ℕ, (L+3)^2+3=12*n+9^(j+1)*(3*m+2)

theorem repr_bound {n b t : ℕ} (he : t+b+2=2*n)
    (hr : ∃ x y z : ℤ, (b:ℤ)^2-6*t=form x y z) :
    12*n ≤ cap b ∧ ¬Exceptional n b := by
  obtain ⟨x,y,z,h⟩ := hr
  have he' : (t:ℤ)+b+2=2*n := by exact_mod_cast he
  have hd : ((b:ℤ)+3)^2+3=12*n+form x y z := by linarith
  constructor
  · have ht : 12*(n:ℤ) ≤ ((b:ℤ)+3)^2+3 := by
      rw [hd,form]
      nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    unfold cap
    exact_mod_cast ht
  rintro ⟨j,m,hf⟩
  have hz : ((b:ℤ)+3)^2+3=12*n+9^(j+1)*(3*(m:ℤ)+2) := by exact_mod_cast hf
  exact no_form x y z m (j+1) (by linarith)

theorem floor_bound {n b L : ℕ} (hl : (L+2)^2+3 < 12*n)
    (hb : 12*n ≤ cap b) : L ≤ b := by
  by_contra! h
  have := Nat.pow_le_pow_left (show b+3 ≤ L+2 by omega) 2
  unfold cap at *
  omega

private theorem zero_equi {fs : List Face} (hz : errSum fs ≤ 0)
    (he : ∀ a ∈ fs, a.Equi ∨ a.RightIso) : ∀ a ∈ fs, a.Equi := by
  intro a ha
  rcases he a ha with h|h
  · exact h
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  rw [show errSum (u++a::v)=errSum u+(a.dev+errSum v) by simp [errSum]] at hz
  have h1 : a.x-π/3 ≤ a.dev := le_max_left _ _
  linarith [err_nonneg u,err_nonneg v,pi_pos,h.1]

private theorem equi_sum {fs : List Face} (he : ∀ a ∈ fs, a.Equi) :
    areaSum fs=(fs.length:ℝ)*√3 := by
  induction fs with
  | nil => simp [areaSum]
  | cons a fs ih =>
    have ht := he a (List.mem_cons_self ..)
    have ha : a.area=√3 := by
      rw [Face.area,ht.1,ht.2.2.2.2.1,ht.2.2.2.2.2,sin_pi_div_three]
      ring
    specialize ih (fun b hb => he b (List.mem_cons_of_mem _ hb))
    simp only [areaSum,List.map_cons,List.sum_cons,ha,List.length_cons,Nat.cast_add,
      Nat.cast_one] at ih ⊢
    linarith

namespace Mesh
variable {n : ℕ} (m : Mesh n)

def b : ℕ := (m.first::m.rest).length
def outline : ℝ := border (m.first::m.rest)
def A : ℝ := areaSum (faces m.tiles) + areaSum m.removed
def P : ℝ := m.outline - stretchSum m.removed
def error : ℝ := scale*errSum (faces m.tiles)+debt (exterior m.first m.rest)

def Sharp (p : ℕ) : Prop :=
  m.b=p ∧ m.removed=[] ∧ m.P=2*(p:ℝ) ∧ ∀ f ∈ faces m.tiles, f.Equi

theorem error_lower : (m.r:ℝ) ≤ m.error := by
  have he := mul_le_mul_of_nonneg_left (peel_bounds m.peels).2 scale_pos.le
  unfold error
  linarith [congrArg (fun x => x * (m.r:ℝ)) scale_pi,debt_nonneg (exterior m.first m.rest)]

theorem basic : candidate n m.b + 2*alpha*m.error ≤ m.A+m.P ∧
    (m.A+m.P ≤ candidate n m.b + 2*alpha*m.error →
      m.removed=[] ∧ m.outline=2*(m.b:ℝ) ∧
      ∀ f ∈ faces m.tiles, f.Equi ∨ f.RightIso) := by
  have ho : 2*(m.b:ℝ) ≤ m.outline := (border_min m.paved.lengths).1
  have he : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,b]
    exact_mod_cast m.euler
  have hi : ((faces m.tiles).length:ℝ)*√3+2*(m.b:ℝ)=candidate n m.b := by
    unfold candidate alpha
    linarith [congrArg (fun x => x*√3) he]
  have hr : 2*alpha*m.error=β*errSum (faces m.tiles)+
      2*(2-√3)*debt (exterior m.first m.rest) := by
    rw [error,alpha,← rate];ring
  have hc := m.cuts.account
  have ht := hc.1
  have hg := grouped_area m.paired
  rw [hr,A,P]
  constructor
  · linarith
  intro hu
  exact ⟨hc.2 (by linarith), by linarith, face_slack m.paired (by linarith)⟩

theorem close_round (L : ℕ) (hl : (L+2)^2+3 < 12*n)
    (hc : m.A+m.P ≤ candidate n (L+1)) :
    L ≤ m.b ∧ ¬Exceptional n m.b := by
  have hk : L ≤ m.b+m.r := floor_bound hl (isoperimetric (peel_bounds m.peels).1)
  have hkr : (L:ℝ) ≤ m.b+(m.r:ℝ) := by exact_mod_cast hk
  have hd : (m.b:ℝ)+2*m.error ≤ L+1 := by
    apply le_of_mul_le_mul_left _ alpha_pos
    have hi := m.basic.1
    simp only [candidate,Nat.cast_add,Nat.cast_one] at hi hc
    linarith
  have hlow := m.error_lower
  have ht : m.error ≤ 1 := by linarith
  have hf : ∃ x y z : ℤ, (m.b:ℤ)^2-6*m.tiles.length=form x y z := by
    rcases ht.eq_or_lt with h|h
    · have he : m.A+m.P ≤ candidate n m.b+2*alpha*m.error := by
        have hp := mul_le_mul_of_nonneg_left hkr alpha_pos.le
        have hr := mul_le_mul_of_nonneg_left hlow alpha_pos.le
        simp only [candidate,Nat.cast_add,Nat.cast_one] at hc ⊢
        linarith [congrArg (fun x => alpha*x) h]
      obtain ⟨hr,hb,hs⟩ := m.basic.2 he
      have hg : debt (exterior m.first m.rest) ≤ 0 := by
        have ha := m.cuts.account.1
        rw [hr] at ha
        simp only [areaSum,stretchSum,List.map_nil,List.sum_nil,sub_zero] at ha
        apply nonpos_of_mul_nonpos_right ha
        linarith [rt3_bounds.2]
      exact round_limit m.paved (by unfold error at h; linarith [debt_nonneg (exterior m.first m.rest)]) hg hb.le
        (fun a ha => hs a.f (List.mem_map_of_mem ha))
    exact round_small m.paved h
  have ho := repr_bound (n:=n) (b:=m.b) m.euler hf
  exact ⟨floor_bound hl ho.1,ho.2⟩

theorem value_iff (p : ℕ) (hb : p ≤ m.b) :
    candidate n p ≤ m.A+m.P ∧ (m.A+m.P=candidate n p ↔ m.Sharp p) := by
  have ho : 0 ≤ m.error := (Nat.cast_nonneg m.r).trans m.error_lower
  have hm := m.basic.1
  have hp : candidate n p ≤ candidate n m.b := by
    unfold candidate
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) alpha_pos.le)
  have hw := mul_nonneg alpha_pos.le ho
  refine ⟨by linarith,?_,?_⟩
  · intro hv
    have hz : m.error ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ alpha_pos
      linarith
    have he : (m.b:ℝ) ≤ p := by
      apply le_of_mul_le_mul_left _ alpha_pos
      unfold candidate at hm hv
      linarith
    have hk : m.b=p := Nat.le_antisymm (by exact_mod_cast he) hb
    obtain ⟨hr,hb',ht⟩ := m.basic.2 (by linarith)
    have hd : errSum (faces m.tiles) ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ scale_pos
      unfold error at hz
      linarith [debt_nonneg (exterior m.first m.rest)]
    exact ⟨hk,hr,by simp [P,hr,hb',hk,stretchSum],zero_equi hd ht⟩
  rintro ⟨h1,h2,h3,h4⟩
  have he : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,b]
    exact_mod_cast m.euler
  rw [h1] at he
  rw [h3,A,h2,equi_sum h4]
  simp only [areaSum,List.map_nil,List.sum_nil,candidate,alpha]
  linarith [congrArg (fun x => x*√3) he]

end Mesh

/-- floor(sqrt(12n-4))-2 = ceil(sqrt(12n-3))-3 for n ≥ 2. -/
def threshold (n : ℕ) := Nat.sqrt (12*n-4) - 2

theorem threshold_bounds {n : ℕ} (hn : 2 ≤ n) :
    (threshold n + 2)^2+3 < 12*n ∧ 12*n ≤ cap (threshold n) := by
  have h : 2 ≤ Nat.sqrt (12*n-4) := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hv : threshold n + 2 = Nat.sqrt (12*n-4) := Nat.sub_add_cancel h
  have hu : threshold n + 3 = (Nat.sqrt (12*n-4)).succ := by omega
  rw [hv,cap,hu]
  have := Nat.sqrt_le' (12*n-4)
  have := Nat.lt_succ_sqrt' (12*n-4)
  omega

open scoped Classical in
def bestSteps (n : ℕ) :=
  if Exceptional n (threshold n) then threshold n + 1 else threshold n

theorem candidate_mono (n : ℕ) {p q : ℕ} (h : p ≤ q) :
    candidate n p ≤ candidate n q :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast h) alpha_pos.le)

/-- Full bound and both equality directions on an abstract mesh certificate.
Admissible real configurations supply these certificates in the paper. -/
theorem certificate_theorem {n : ℕ} (hn : 2 ≤ n) (m : Mesh n) :
    candidate n (bestSteps n) ≤ m.A+m.P ∧
    (m.A+m.P = candidate n (bestSteps n) ↔ m.Sharp (bestSteps n)) := by
  rcases le_or_gt (m.A+m.P) (candidate n (threshold n+1)) with hc|hc
  · have ht := m.close_round _ (threshold_bounds hn).1 hc
    apply m.value_iff
    unfold bestSteps
    split
    · rename_i he
      exact Nat.succ_le_of_lt (lt_of_le_of_ne ht.1 (fun h => ht.2 (h ▸ he)))
    exact ht.1
  have hs : bestSteps n ≤ threshold n + 1 := by unfold bestSteps; split <;> omega
  have ht := (candidate_mono n hs).trans_lt hc
  refine ⟨ht.le, fun h => False.elim (ht.ne' h), fun h => ?_⟩
  exact (m.value_iff _ h.1.ge).2.mpr h

theorem exceptional_121 (m : Mesh 121) :
    74+203*√3+π ≤ m.A+m.P+π ∧
    (m.A+m.P+π = 74+203*√3+π ↔ m.Sharp 37) := by
  have hx : threshold 121 = 36 := by
    have ha : 38 ≤ Nat.sqrt (12*121-4) := Nat.le_sqrt'.mpr (by decide)
    have hb : Nat.sqrt (12*121-4) < 39 := Nat.sqrt_lt'.mpr (by decide)
    unfold threshold
    omega
  have h : Exceptional 121 (threshold 121) := ⟨0,2,by rw [hx]; decide⟩
  have he : bestSteps 121=37 := by rw [bestSteps,ite_eq_left h,hx]
  have ht := certificate_theorem (by decide : 2 ≤ 121) m
  rw [he] at ht
  have hl : candidate 121 37=74+203*√3 := by norm_num [candidate,alpha]; ring
  rw [hl] at ht
  exact ⟨by linarith [ht.1], by rw [add_left_inj]; exact ht.2⟩

end GroemerDisks
end

