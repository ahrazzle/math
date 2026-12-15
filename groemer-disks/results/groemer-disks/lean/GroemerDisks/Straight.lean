module
public import GroemerDisks.Bearings
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {e f j : Arc}

theorem angle_span {x : ℝ} (_h0 : 0 < x) (h1 : x < 2*π) (hs : 0 ≤ sin x) :
    x ≤ π := by
  by_contra! h
  have hh := sin_pos_of_pos_of_lt_pi (show 0 < x-π by linarith) (by linarith)
  rw [sin_sub_pi] at hh
  linarith

theorem equal_rays (he : e ∈ rim S) (hf : f ∈ rim S)
    (hz : det (vec e) (vec f)=0) (hp : 0 < dot (vec e) (vec f)) :
    bearing e=bearing f := by
  rw [polar_det] at hz
  rw [polar_dot] at hp
  have pos := mul_pos (edge_norm he) (edge_norm hf)
  have hs := (mul_eq_zero.mp hz).resolve_left pos.ne'
  have hc := pos_of_mul_pos_right hp pos.le
  have aux (x : ℝ) (h1 : 0 < x) (h2 : x < 2*π)
      (h3 : sin x=0) (h4 : 0 < cos x) : False := by
    rcases (angle_span h1 h2 h3.ge).eq_or_lt with h|h
    · rw [h,cos_pi] at h4; linarith
    exact (sin_pos_of_pos_of_lt_pi h1 h).ne' h3
  have he1 : -π < bearing e := Complex.neg_pi_lt_arg _
  have hf1 : -π < bearing f := Complex.neg_pi_lt_arg _
  have he2 : bearing e ≤ π := Complex.arg_le_pi _
  have hf2 : bearing f ≤ π := Complex.arg_le_pi _
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact aux _ (sub_pos.mpr h) (by linarith) hs hc
  apply aux (bearing e-bearing f) (sub_pos.mpr h) (by linarith)
  · rw [← neg_sub, sin_neg,hs,neg_zero]
  rw [← neg_sub,cos_neg]; exact hc

theorem aligned_det {t : ℝ} {p q : ℂ} (hz : side t q = side t p) (x : ℂ) :
    orient p q x = (along t q-along t p)*(side t x-side t p) := by
  simp only [orient,det,along,side,Complex.sub_im,Complex.sub_re] at hz ⊢
  linear_combination -(cos t*(x.re-p.re)+sin t*(x.im-p.im))*hz -
    ((q.re-p.re)*(x.im-p.im)-(q.im-p.im)*(x.re-p.re))*sin_sq_add_cos_sq t

theorem aligned_dot {t : ℝ} {p q : ℂ} (hz : side t q = side t p) (x : ℂ) :
    dot (q-p) (x-p) = (along t q-along t p)*(along t x-along t p) := by
  simp only [dot,along,side,Complex.sub_im,Complex.sub_re] at hz ⊢
  linear_combination (cos t*(x.im-p.im)-sin t*(x.re-p.re))*hz -
    ((q.re-p.re)*(x.re-p.re)+(q.im-p.im)*(x.im-p.im))*sin_sq_add_cos_sq t

def LastOnLine (S : Finset ℂ) (e : Arc) :=
  ∀ x ∈ S, side (bearing e) x=side (bearing e) e.1 →
    along (bearing e) x ≤ along (bearing e) e.2

theorem forward_edge (he : e ∈ rim S) (h : ¬LastOnLine S e) :
    ∃ j ∈ rim S, j.1=e.2 ∧ bearing j=bearing e := by
  unfold LastOnLine at h
  push Not at h
  let t := bearing e
  let A := S.filter fun x => side t x=side t e.1 ∧ along t e.2 < along t x
  obtain ⟨x,hx,h0,h1⟩ := h
  obtain ⟨y,hy,hm⟩ := A.exists_min_image (along t) ⟨x,mem_filter.mpr ⟨hx,h0,h1⟩⟩
  obtain ⟨hy,hy0,hy1⟩ := mem_filter.mp hy
  have hz := hy0.trans (endpoint he).1.symm
  have pos := sub_pos.mpr hy1
  have hr : (e.2,y) ∈ rim S := by
    apply mem_rim.mpr
    refine ⟨(edge_data he).right,hy,fun h => hy1.ne (congrArg _ h),?_,?_⟩
    · intro p hp
      rw [aligned_det hz]
      exact mul_nonneg pos.le (sub_nonneg.mpr ((endpoint he).1.le.trans (supported he hp)))
    intro p hp hh
    rw [aligned_det hz] at hh
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left pos.ne')
    rw [aligned_dot hz,aligned_dot hz]
    rcases le_or_gt (along t p) (along t e.2) with h|h
    · exact .inl (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr h))
    exact .inr (mul_le_mul_of_nonneg_left (sub_le_sub (hm p
      (mem_filter.mpr ⟨hp,eq.trans (endpoint he).1,h⟩)) le_rfl) pos.le)
  refine ⟨_,hr,rfl,(equal_rays he hr ?_ ?_).symm⟩
  · change det (vec e) (y-e.2) = 0
    rw [bearing_det,hz,sub_self,mul_zero]
  change 0 < dot (vec e) (y-e.2)
  rw [bearing_dot]
  exact mul_pos (edge_norm he) pos

theorem key_lt : key e < key f ↔ bearing e < bearing f ∨
    bearing e=bearing f ∧ along (bearing e) e.1 < along (bearing f) f.1 :=
  Prod.Lex.lt_iff

theorem after_parallel (he : e ∈ rim S) (hf : f ∈ rim S) (h : key e < key f)
    (h0 : bearing e=bearing f) :
    along (bearing e) e.2 ≤ along (bearing e) f.1 := by
  have hh := ((key_lt.mp h).resolve_left h0.not_lt).2
  rw [← h0] at hh
  exact adjacent_site he (edge_data hf).left (same_line he hf h0).1 hh

end GroemerDisks.Plane.Net
end

