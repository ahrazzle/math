module
public import GroemerDisks.Gluing
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def bearing (e : Arc) := (vec e).arg
def along (t : ℝ) (x : ℂ) := cos t*x.re + sin t*x.im
def side (t : ℝ) (x : ℂ) := cos t*x.im - sin t*x.re
def key (e : Arc) := toLex (bearing e,along (bearing e) e.1)

variable {e f j : Arc}

theorem bearing_det (e : Arc) (x y : ℂ) :
    det (vec e) (x-y) = ‖vec e‖*(side (bearing e) x - side (bearing e) y) := by
  unfold bearing side
  rw [mul_sub,mul_sub,mul_sub,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  simp only [det,Complex.sub_im,Complex.sub_re]; ring

theorem bearing_dot (e : Arc) (x y : ℂ) :
    dot (vec e) (x-y) = ‖vec e‖*(along (bearing e) x - along (bearing e) y) := by
  unfold bearing along
  rw [mul_sub,mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  simp only [dot,Complex.sub_im,Complex.sub_re]; ring

theorem polar_det (e f : Arc) :
    det (vec e) (vec f) = ‖vec e‖*‖vec f‖*sin (bearing f-bearing e) := by
  have h := bearing_det e f.2 f.1
  change det (vec e) (vec f)=_ at h
  rw [h,mul_assoc]
  congr 1
  unfold side
  rw [show cos (bearing e)*f.2.im-sin (bearing e)*f.2.re -
    (cos (bearing e)*f.1.im-sin (bearing e)*f.1.re) =
    cos (bearing e)*(vec f).im-sin (bearing e)*(vec f).re by
      simp only [vec,Complex.sub_im,Complex.sub_re]; ring]
  unfold bearing
  rw [sin_sub,mul_sub,← mul_assoc,← mul_assoc,Complex.norm_mul_sin_arg,
    Complex.norm_mul_cos_arg]; ring

theorem polar_dot (e f : Arc) :
    dot (vec e) (vec f) = ‖vec e‖*‖vec f‖*cos (bearing f-bearing e) := by
  have h := bearing_dot e f.2 f.1
  change dot (vec e) (vec f)=_ at h
  rw [h,mul_assoc]
  congr 1
  unfold along
  rw [show cos (bearing e)*f.2.re+sin (bearing e)*f.2.im -
    (cos (bearing e)*f.1.re+sin (bearing e)*f.1.im) =
    cos (bearing e)*(vec f).re+sin (bearing e)*(vec f).im by
      simp only [vec,Complex.sub_im,Complex.sub_re]; ring]
  unfold bearing
  rw [cos_sub,mul_add,← mul_assoc,← mul_assoc,Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg]; ring

theorem coord_eq (t : ℝ) {x y : ℂ} (ha : along t x = along t y)
    (hb : side t x = side t y) : x=y := by
  unfold along at ha
  unfold side at hb
  apply Complex.ext
  · linear_combination cos t*ha - sin t*hb - (x.re-y.re)*sin_sq_add_cos_sq t
  · linear_combination sin t*ha + cos t*hb - (x.im-y.im)*sin_sq_add_cos_sq t

theorem edge_data (he : e ∈ rim S) : HullSide S e.1 e.2 := mem_rim.mp he

theorem edge_norm (he : e ∈ rim S) : 0 < ‖vec e‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (edge_data he).ne.symm)

theorem supported (he : e ∈ rim S) {x : ℂ} (hx : x ∈ S) :
    side (bearing e) e.1 ≤ side (bearing e) x := by
  have hh : 0 ≤ det (vec e) (x-e.1) := (edge_data he).side x hx
  rw [bearing_det] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (edge_norm he))

theorem endpoint (he : e ∈ rim S) :
    side (bearing e) e.2=side (bearing e) e.1 ∧ along (bearing e) e.1 < along (bearing e) e.2 := by
  have h0 : det (vec e) (e.2-e.1)=0 := by simp [det,vec,mul_comm]
  rw [bearing_det] at h0
  have h1 : 0 < dot (vec e) (e.2-e.1) := len_pos (edge_data he).ne
  rw [bearing_dot] at h1
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (edge_norm he).ne'),
    sub_pos.mp (pos_of_mul_pos_right h1 (edge_norm he).le)⟩

theorem adjacent_site (he : e ∈ rim S) {x : ℂ} (hx : x ∈ S)
    (ha : side (bearing e) x=side (bearing e) e.1)
    (hb : along (bearing e) e.1 < along (bearing e) x) :
    along (bearing e) e.2 ≤ along (bearing e) x := by
  have h0 : det (vec e) (x-e.1)=0 := by rw [bearing_det,ha,sub_self,mul_zero]
  have hh := (edge_data he).short x hx h0
  change dot (vec e) (x-e.1) ≤ 0 ∨ dot (vec e) (e.2-e.1) ≤ dot (vec e) (x-e.1) at hh
  rw [bearing_dot,bearing_dot] at hh
  have := le_of_mul_le_mul_left
    (hh.resolve_left (mul_pos (edge_norm he) (sub_pos.mpr hb)).not_ge) (edge_norm he)
  linarith

theorem same_line (he : e ∈ rim S) (hf : f ∈ rim S) (eq : bearing e=bearing f) :
    side (bearing e) f.1=side (bearing e) e.1 ∧ side (bearing e) f.2=side (bearing e) e.1 := by
  have hh := supported hf (edge_data he).left
  have hh' := (endpoint hf).1
  rw [← eq] at hh hh'
  exact ⟨le_antisymm hh (supported he (edge_data hf).left),
    hh'.trans (le_antisymm hh (supported he (edge_data hf).left))⟩

theorem key_inj (he : e ∈ rim S) (hf : f ∈ rim S) (eq : key e=key f) : e=f := by
  obtain ⟨a,b⟩ := Prod.mk.inj (toLex.injective eq)
  rw [← a] at b
  have p := coord_eq _ b (same_line he hf a).1.symm
  have fwd := (endpoint hf).2
  rw [← a,← b] at fwd
  have h1 := adjacent_site he (edge_data hf).right (same_line he hf a).2 fwd
  have h2 := adjacent_site hf (edge_data he).right (same_line hf he a.symm).2
    (by rw [← a,← b]; exact (endpoint he).2)
  rw [← a] at h2
  exact Prod.ext p (coord_eq _ (le_antisymm h1 h2)
    ((endpoint he).1.trans (same_line he hf a).2.symm))

end GroemerDisks.Plane.Net
end

