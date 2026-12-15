module
public import GroemerDisks.Angles

@[expose] public section
noncomputable section
namespace GroemerDisks

set_option maxHeartbeats 1500000
open Real Set

/-- Positive angles in decreasing order. The common sine-law multiplier is
the circumdiameter, so all side lengths are recovered from these four numbers. -/
structure Face where
  x : ℝ
  y : ℝ
  z : ℝ
  diam : ℝ
  xy : y ≤ x
  yz : z ≤ y
  hz : 0 < z
  sum : x+y+z = π
  hd : 0 < diam
  short : 2 ≤ diam*sin z

def coeff (a : ℝ) : ℝ := min (a^2/4) q

theorem coeff_ge {a : ℝ} (h : 2 ≤ a) : 1 ≤ coeff a :=
  le_min (by nlinarith) q_bounds.1.le

theorem coeff_strict {a : ℝ} (h : 2 < a) : 1 < coeff a :=
  lt_min (by nlinarith) q_bounds.1

theorem coeff_two : coeff 2 = 1 := by
  unfold coeff
  rw [min_eq_left (by linarith [q_bounds.1])]
  norm_num

namespace Face
variable (f : Face)

def a : ℝ := f.diam*sin f.x
def b : ℝ := f.diam*sin f.y
def c : ℝ := f.diam*sin f.z
def area : ℝ := f.b*f.c/2*sin f.x
def Q : ℝ := coeff f.a*cot f.x + coeff f.b*cot f.y + coeff f.c*cot f.z
def dev : ℝ := max (f.x-π/3) (π/3-f.z)

theorem ypos : 0 < f.y := f.hz.trans_le f.yz
theorem xpos : 0 < f.x := f.ypos.trans_le f.xy
theorem xpi : f.x < π := by linarith [f.sum,f.ypos,f.hz]
theorem xbig : π/3 ≤ f.x := by linarith [f.sum,f.xy,f.yz]
theorem yacute : f.y < π/2 := by linarith [f.sum,f.xy,f.hz]
theorem zsmall : f.z ≤ π/3 := by linarith [f.sum,f.xy,f.yz]
theorem sx : 0 < sin f.x := sin_pos_of_pos_of_lt_pi f.xpos f.xpi
theorem sy : 0 < sin f.y := sin_pos_of_pos_of_lt_pi f.ypos (f.xy.trans_lt f.xpi)
theorem sz : 0 < sin f.z := sin_pos_of_pos_of_lt_pi f.hz (f.yz.trans_lt (f.xy.trans_lt f.xpi))
theorem cy : 0 < cot f.y := by linarith [cot_ge f.ypos f.yacute.le, f.yacute]
theorem cz : 0 < cot f.z := by
  have h := f.yz.trans_lt f.yacute
  linarith [cot_ge f.hz h.le]
theorem sxy : sin f.y ≤ sin f.x := by
  by_cases h : f.x ≤ π/2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [f.ypos,pi_pos]) h f.xy
  rw [← sin_pi_sub f.x]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [f.ypos,pi_pos]) (by linarith)
    (by linarith [f.sum,f.hz])
theorem syz : sin f.z ≤ sin f.y :=
  sin_le_sin_of_le_of_le_pi_div_two (by linarith [f.hz,pi_pos]) f.yacute.le f.yz
theorem ba : f.b ≤ f.a := mul_le_mul_of_nonneg_left f.sxy f.hd.le
theorem cb : f.c ≤ f.b := mul_le_mul_of_nonneg_left f.syz f.hd.le
theorem c2 : 2 ≤ f.c := f.short
theorem b2 : 2 ≤ f.b := f.c2.trans f.cb
theorem a2 : 2 ≤ f.a := f.b2.trans f.ba

theorem coslaw : f.a^2 = f.b^2 + f.c^2 - 2*f.b*f.c*cos f.x := by
  unfold a b c
  rw [show f.x=π-(f.y+f.z) by linarith [f.sum],sin_pi_sub,cos_pi_sub,sin_add,cos_add]
  linear_combination f.diam^2 * sin f.z^2 * sin_sq_add_cos_sq f.y +
    f.diam^2 * sin f.y^2 * sin_sq_add_cos_sq f.z

theorem acute (h : f.a^2/4 < q) : f.x < π/2 := by
  by_contra! he
  have hn := cos_nonpos_of_pi_div_two_le_of_le he (by linarith [f.xpi,pi_pos])
  have hk := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2*f.b*f.c from mul_nonneg (by linarith [f.b2]) (by linarith [f.c2])) hn
  nlinarith [f.coslaw, f.c2, f.b2,q_bounds.2]

private theorem summand {u : ℝ} (hu : 0 < sin u) (d : ℝ) :
    (d*sin u)^2/4*cot u = d^2/4*(sin u*cos u) := by
  rw [cot_eq_cos_div_sin]
  field_simp

theorem uncapped_area :
    f.a^2/4*cot f.x + f.b^2/4*cot f.y + f.c^2/4*cot f.z = f.area := by
  have ht : sin f.x*cos f.x+sin f.y*cos f.y+sin f.z*cos f.z =
      2*sin f.x*sin f.y*sin f.z := by
    rw [show f.x=π-(f.y+f.z) by linarith [f.sum],sin_pi_sub,cos_pi_sub,sin_add,cos_add]
    linear_combination -(sin f.z*cos f.z) * sin_sq_add_cos_sq f.y -
      (sin f.y*cos f.y)*sin_sq_add_cos_sq f.z
  unfold area a b c
  rw [summand f.sx, summand f.sy, summand f.sz]
  linear_combination f.diam^2/4 * ht

theorem uncapped (h : f.a^2/4 < q) : f.Q = f.area := by
  have hb : f.b^2/4 < q := by nlinarith [f.ba,f.b2]
  have hc : f.c^2/4 < q := by nlinarith [f.cb,f.c2]
  unfold Q coeff
  rw [min_eq_left h.le,min_eq_left hb.le,min_eq_left hc.le,f.uncapped_area]

theorem dev_eq :
    f.dev = max |f.x-π/3| (max |f.y-π/3| |f.z-π/3|) := by
  apply le_antisymm
  · refine max_le (le_trans (le_abs_self _) (le_max_left ..)) ?_
    exact le_trans (by linarith [neg_le_abs (f.z-π/3)] : π/3-f.z ≤ |f.z-π/3|)
      ((le_max_right ..).trans (le_max_right ..))
  · have hh : f.x-π/3 ≤ f.dev := le_max_left _ _
    have hl : π/3-f.z ≤ f.dev := le_max_right _ _
    apply max_le
    · rw [abs_le]; constructor <;> linarith [f.xy,f.yz]
    apply max_le <;> rw [abs_le] <;> constructor <;> linarith [f.xy,f.yz]

end Face
end GroemerDisks
end

