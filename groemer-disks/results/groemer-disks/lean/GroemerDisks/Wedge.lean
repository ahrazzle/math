module
public import GroemerDisks.Straight
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {e f j : Arc}

theorem at_tip (he : e ∈ rim S) {x : ℂ} (hx : x ∈ S) :
    0 ≤ det (vec e) (x-e.2) := by
  rw [bearing_det,(endpoint he).1]
  exact mul_nonneg (edge_norm he).le (sub_nonneg.mpr (supported he hx))

theorem at_base (he : e ∈ rim S) {x : ℂ} (hx : x ∈ S) :
    0 ≤ det (vec e) (x-e.1) := (edge_data he).side _ hx

theorem bend (he : e ∈ rim S) (hj : j ∈ rim S) (hp : j.1=e.2) :
    0 ≤ det (vec e) (vec j) := by
  change 0 ≤ det (vec e) (j.2-j.1)
  rw [hp]
  exact at_tip he (edge_data hj).right

theorem wedge_zero {u v w z : ℂ} (h : 0 ≤ det u w) (a : 0 < det u v)
    (b : 0 < det v w) (x : 0 ≤ det u z) (y : 0 ≤ det w z) (k : det v z ≤ 0) :
    det u z = 0 := by
  have eq : det u w * det v z = det v w * det u z + det u v * det w z := by
    unfold det; ring
  by_contra ne
  linarith [mul_nonpos_of_nonneg_of_nonpos h k,mul_nonneg a.le y,mul_pos b (lt_of_le_of_ne x (Ne.symm ne))]

theorem no_between (he : e ∈ rim S) (hj : j ∈ rim S) (hf : f ∈ rim S)
    (hp : j.1=e.2) (a : 0 < det (vec e) (vec f)) (b : 0 < det (vec f) (vec j)) :
    False := by
  have hz (x : ℂ) (hx : x ∈ S) (h : 0 ≤ det (vec f) (e.2-x)) : det (vec e) (x-e.2)=0 := by
    apply wedge_zero (bend he hj hp) a b (at_tip he hx)
    · rw [← hp]; exact at_base hj hx
    unfold det at h ⊢
    simp only [Complex.sub_im,Complex.sub_re] at h ⊢
    linarith
  have h1 := hz f.1 (edge_data hf).left (at_base hf (edge_data he).right)
  have h2 := hz f.2 (edge_data hf).right (at_tip hf (edge_data he).right)
  change 0 < det (vec e) (f.2-f.1) at a
  simp only [det,Complex.sub_re,Complex.sub_im] at a h1 h2
  linarith

theorem behind {u v z : ℂ} (hv : 0 < dot v v)
    (h : 0 ≤ det u v) (k : det u v=0 → dot u v ≤ 0)
    (ha : det v z=0) (hb : dot v z < 0) (hc : 0 ≤ det u z) (hu : 0 < dot u u) :
    det u z=0 ∧ 0 < dot u z := by
  have h1 : dot v v*det u z=dot v z*det u v+dot u v*det v z := by
    unfold det dot; ring
  have h2 : dot v v*dot u z=dot v z*dot u v-det u v*det v z := by
    unfold det dot; ring
  rw [ha,mul_zero,add_zero] at h1
  rw [ha,mul_zero,sub_zero] at h2
  have he : det u v=0 := by
    by_contra ne
    linarith [mul_nonneg hv.le hc,mul_neg_of_neg_of_pos hb (lt_of_le_of_ne h (Ne.symm ne))]
  rw [he,mul_zero] at h1
  refine ⟨(mul_eq_zero.mp h1).resolve_left hv.ne',?_⟩
  have hn : dot u v < 0 := by
    rcases (k he).eq_or_lt with h|h
    · have hh : dot u u*dot v v=dot u v^2+det u v^2 := by unfold dot det; ring
      rw [h,he] at hh
      linarith [mul_pos hu hv]
    exact h
  exact pos_of_mul_pos_right (h2.symm ▸ mul_pos_of_neg_of_neg hb hn) hv.le

theorem first_on_line (he : e ∈ rim S) (hj : j ∈ rim S) (hp : j.1=e.2)
    (hl : LastOnLine S e) (hne : bearing e ≠ bearing j) :
    ∀ x ∈ S, side (bearing j) x=side (bearing j) j.1 →
      along (bearing j) j.1 ≤ along (bearing j) x := by
  intro x hx hh
  by_contra! h
  have h0 : det (vec j) (x-e.2)=0 := by rw [← hp,bearing_det,hh,sub_self,mul_zero]
  have h1 : dot (vec j) (x-e.2)<0 := by
    rw [← hp,bearing_dot]
    exact mul_neg_of_pos_of_neg (edge_norm hj) (sub_neg.mpr h)
  have h2 := behind (len_pos (edge_data hj).ne) (bend he hj hp)
    (fun hz => le_of_not_gt (fun hh => hne (equal_rays he hj hz hh)))
    h0 h1 (at_tip he hx) (len_pos (edge_data he).ne)
  obtain ⟨a,b⟩ := h2
  rw [bearing_det,(endpoint he).1] at a
  rw [bearing_dot] at b
  exact (sub_pos.mp (pos_of_mul_pos_right b (edge_norm he).le)).not_ge
    (hl x hx (sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (edge_norm he).ne')))

end GroemerDisks.Plane.Net
end

