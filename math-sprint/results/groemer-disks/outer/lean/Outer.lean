module
public import GroemerDisks

@[expose] public section
noncomputable section
namespace GroemerDisks.Outer
open Real Notch
set_option maxHeartbeats 2500000

def tau : ℝ := π/3
def gamma : ℝ := 2*β
def credit (x : ℝ) := 0.57*min (x-2) 0.63
def transfer (a : ℝ) := min (1.04*(a-2)) 1.49
def capacity (x : ℝ) := ((x+3)^2+3)/12

theorem narrow : 1.0716 < 4*alpha ∧ 4*alpha < 1.072 ∧
    1.02 < gamma ∧ gamma < 1.024 ∧ 2 < 1.91*tau := by
  have hr : √3 < (1.7321 : ℝ) := by nlinarith [rt3_sq,rt3_bounds.1]
  have hg : gamma*π = 12*(2-√3) := by unfold gamma; linarith [beta_pi]
  unfold alpha tau
  refine ⟨by linarith,by linarith [rt3_bounds.1],?_,?_,by linarith [pi_gt_d4]⟩
  · apply lt_of_mul_lt_mul_right _ pi_pos.le
    linarith [pi_lt_d4]
  · apply lt_of_mul_lt_mul_right _ pi_pos.le
    linarith [pi_gt_d4,rt3_bounds.1]

theorem merge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    capacity x + capacity y ≤ capacity (x+y+2) := by
  unfold capacity
  nlinarith [mul_nonneg hx hy]

theorem no_spare {b L n : ℝ} (hb : b ≤ L-1) (hn : capacity (L-1) < n) :
    b + capacity (L-7) < n := by
  unfold capacity at *
  linarith

theorem budget {j r U T : ℝ} (hj : 1 ≤ j) (hr : j ≤ r)
    (hc : r = j ∨ j+1 ≤ r) (hu : 4*alpha*r ≤ U)
    (ht : 0 ≤ T) (hb : U+T ≤ j+1) :
    r=j ∧ T < 0.929 ∧ j < 14 := by
  have e := mul_lt_mul_of_pos_right narrow.1 (show 0 < r by linarith)
  rcases hc with h|h
  · exact ⟨h,by linarith,by linarith⟩
  · linarith

theorem forbidden_bonus {j U T : ℝ} (hj : 1 ≤ j)
    (h : 4*alpha*j+0.929 ≤ U+T) : j+1 < U+T := by
  linarith [mul_lt_mul_of_pos_right narrow.1 (show 0 < j by linarith)]

theorem paired {a x y z t d w I J : ℝ}
    (hi : transfer a+1.91*d-credit x-credit y ≤ I)
    (hj : 1.91*w+credit z+credit t-transfer a ≤ J) :
    1.91*(w+d)+credit z+credit t-credit x-credit y ≤ I+J := by
  linarith

theorem double_fan {m D t : ℝ} (hm : 4 ≤ m) (hd : (m-3)*tau ≤ D+t) :
    0.478 < 1.4*(D+t)-0.494*(m-2) := by
  unfold tau at *
  linarith [mul_le_mul_of_nonneg_right pi_gt_d4.le (show 0 ≤ m-3 by linarith)]

theorem single_fan {m D t : ℝ} (hd : (m-3)*tau ≤ D+t) :
    2*(0.70*tau)+(m-4)*(1.4*tau) ≤ 1.4*(D+t) := by
  linarith

theorem restored_tip {m D t V v b : ℝ} (hm : 4 ≤ m)
    (hd : (m-3)*tau ≤ D+t) (hv : v/2-b/4 ≤ V) :
    v/4-0.312 ≤ 0.5*(D+t-(tau-V)) - 0.156*(m-2)+0.125*b := by
  unfold tau at *
  linarith [mul_le_mul_of_nonneg_right pi_gt_d4.le (show 0 ≤ m-4 by linarith)]

private theorem trig_lower {x a b : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) (hb : x ≤ b) :
    1-b^2/2 ≤ cos x ∧ a-b^3/6 ≤ sin x := by
  have ht : 0 ≤ x := by linarith
  have h₂ := pow_le_pow_left₀ ht hb 2
  have h₃ := pow_le_pow_left₀ ht hb 3
  exact ⟨by linarith [one_sub_sq_div_two_le_cos (x:=x)],by linarith [sin_ge_sub_cube ht]⟩

private theorem profile_lower {v r s : ℝ} (hs : s ≤ sin v) (hc : r ≤ cos (v/2)) :
    2*s-4*1.36605*(1-r) ≤ profile v := by
  have hr : critical ≤ 1.36605 := by unfold critical; nlinarith [rt3_sq,rt3_bounds.1]
  unfold profile
  linarith [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (cos_le_one (v/2)))]

theorem low_endpoint : 0.933 < profile (19*π/90) := by
  obtain ⟨ca,sa⟩ := trig_lower (x:=2*π/45) (a:=0.13962) (b:=0.13963)
    (by norm_num) (by linarith [pi_gt_d4]) (by linarith [pi_lt_d4])
  obtain ⟨cb,sb⟩ := trig_lower (x:=11*π/180) (a:=0.19198) (b:=0.19199)
    (by norm_num) (by linarith [pi_gt_d4]) (by linarith [pi_lt_d4])
  have hs : 0.61562 ≤ sin (19*π/90) := by
    rw [show 19*π/90=π/6+2*π/45 by ring,sin_add,sin_pi_div_six,cos_pi_div_six]
    linarith [mul_le_mul_of_nonneg_right rt3_bounds.1.le
      (show 0 ≤ sin (2*π/45) by linarith)]
  have hc : 0.94543 ≤ cos (19*π/90/2) := by
    rw [show 19*π/90/2=π/6-11*π/180 by ring,cos_sub,sin_pi_div_six,cos_pi_div_six]
    linarith [mul_le_mul_of_nonneg_right rt3_bounds.1.le
      (show 0 ≤ cos (11*π/180) by linarith)]
  linarith [profile_lower hs hc]

theorem high_endpoint : 0.94 < profile (11*π/30) := by
  obtain ⟨ca,sa⟩ := trig_lower (x:=π/30) (a:=0.10471) (b:=0.10473)
    (by norm_num) (by linarith [pi_gt_d4]) (by linarith [pi_lt_d4])
  obtain ⟨cb,_⟩ := trig_lower (x:=π/60) (a:=0) (b:=0.05237)
    (by norm_num) (by linarith [pi_gt_d4]) (by linarith [pi_lt_d4])
  have hs : 0.9134 ≤ sin (11*π/30) := by
    rw [show 11*π/30=π/3+π/30 by ring,sin_add,sin_pi_div_three,cos_pi_div_three]
    linarith [mul_le_mul_of_nonneg_right rt3_bounds.1.le
      (show 0 ≤ cos (π/30) by linarith)]
  have hc : 0.8386 ≤ cos (11*π/30/2) := by
    rw [show 11*π/30/2=π/6+π/60 by ring,cos_add,sin_pi_div_six,cos_pi_div_six]
    linarith [mul_le_mul_of_nonneg_right rt3_bounds.1.le
      (show 0 ≤ cos (π/60) by linarith),sin_le (show 0 ≤ π/60 by linarith [pi_pos]),pi_lt_d4]
  linarith [profile_lower hs hc]

theorem short_price {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 19*π/90) :
    1.4*v ≤ profile v := by
  let t := v/(19*π/90)
  have hp := pi_pos
  have ht : 0 ≤ t := div_nonneg hv (by linarith)
  have hu' : t ≤ 1 := (div_le_one (by linarith : 0 < 19*π/90)).mpr hu
  have h := Notch.chord (x:=0) (y:=19*π/90) le_rfl (by linarith)
    (by linarith) (by linarith) (sub_nonneg.mpr hu') ht (by ring)
  have et : t*(19*π/90)=v := div_mul_cancel₀ _ (by linarith : 19*π/90 ≠ 0)
  rw [mul_zero,zero_add,et,show profile 0 = 0 by simp [profile]] at h
  linarith [mul_le_mul_of_nonneg_left low_endpoint.le ht,
    mul_le_mul_of_nonneg_left pi_lt_d4.le ht]

theorem middle_price {v : ℝ} (hl : 19*π/90 ≤ v) (hu : v ≤ 11*π/30) :
    0.929 < profile v := by
  let t := (v-19*π/90)/(11*π/30-19*π/90)
  have hp := pi_pos
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have hu' : t ≤ 1 := (div_le_one (by linarith : 0 < 11*π/30-19*π/90)).mpr (by linarith)
  have h := Notch.chord (x:=19*π/90) (y:=11*π/30) (by linarith) (by linarith)
    (by linarith) (by linarith) (sub_nonneg.mpr hu') ht (by ring)
  have et : t*(11*π/30-19*π/90)=v-19*π/90 :=
    div_mul_cancel₀ _ (by linarith : 11*π/30-19*π/90 ≠ 0)
  rw [show (1-t)*(19*π/90)+t*(11*π/30)=v by linarith] at h
  linarith [mul_le_mul_of_nonneg_left high_endpoint.le ht,
    mul_le_mul_of_nonneg_left low_endpoint.le (sub_nonneg.mpr hu')]

theorem restored_surplus {v : ℝ} (hl : 11*π/30 ≤ v) (hu : v ≤ π/2) :
    0.929 < 1+profile v-gamma*(2*tau-v)+v/4-0.312 ∧
    1.91*(2*tau-v) < 1+profile v := by
  let t := (v-11*π/30)/(π/2-11*π/30)
  have hp := pi_pos
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have hu' : t ≤ 1 := (div_le_one (by linarith : 0 < π/2-11*π/30)).mpr (by linarith)
  have h := Notch.chord (x:=11*π/30) (y:=π/2) (by linarith) (by linarith)
    (by linarith) le_rfl (sub_nonneg.mpr hu') ht (by ring)
  have idt : t*(π/2-11*π/30)=v-11*π/30 :=
    div_mul_cancel₀ _ (by linarith : π/2-11*π/30 ≠ 0)
  rw [show (1-t)*(11*π/30)+t*(π/2)=v by linarith] at h
  have ee := mul_le_mul_of_nonneg_left high_endpoint.le (sub_nonneg.mpr hu')
  have ff := mul_le_mul_of_nonneg_left at_half.le ht
  have gg := mul_le_mul_of_nonneg_right pi_gt_d4.le ht
  have hh := mul_le_mul_of_nonneg_right narrow.2.2.2.1.le
    (show 0 ≤ 2*tau-v by unfold tau; linarith)
  unfold tau at *
  constructor <;> linarith [pi_lt_d4]

theorem step {K h U creditIn creditOut : ℝ} (hh : 0 ≤ h)
    (hc : 1.91*tau*K-2*h+creditOut-creditIn ≤ U) :
    1.91*tau*(K-h)+creditOut-creditIn ≤ U := by
  linarith [mul_le_mul_of_nonneg_right narrow.2.2.2.2.le hh]

/-- One entry records the gain K-h, the price received from its parent,
the price passed to its child and the net surplus of this layer. -/
structure Entry where
  gain : ℝ
  incoming : ℝ
  outgoing : ℝ
  net : ℝ
  paid : 1.91*tau*gain + outgoing-incoming ≤ net

def links : List Entry → ℝ → ℝ → Prop
  | [], x, y => x=y
  | e::es, x, y => e.incoming=x ∧ links es e.outgoing y

theorem telescope (es : List Entry) {x y : ℝ} (h : links es x y) :
    1.91*tau*(es.map Entry.gain).sum + y-x ≤ (es.map Entry.net).sum := by
  induction es generalizing x with
  | nil => simp only [links] at h; simp [h]
  | cons e es ih =>
    obtain ⟨hx,hs⟩ := h
    simp only [List.map_cons,List.sum_cons]
    linarith [e.paid,ih hs]

theorem obstruction {j k U : ℝ} (hk : 1 ≤ k) (hj : k ≤ j)
    (hu : 1.91*tau*k+4*alpha*(j-k) ≤ U) : j+1 < U := by
  linarith [mul_lt_mul_of_pos_right narrow.2.2.2.2 (show 0 < k by linarith),
    mul_le_mul_of_nonneg_right narrow.1.le (sub_nonneg.mpr hj)]

def strong : ℝ := 1.96*tau

theorem double_chord {u v w t x y : ℝ} (hw : w+t ≤ tau)
    (hu : x+0.20 ≤ u+0.70*(tau/2-w))
    (hv : y+0.20 ≤ v+0.70*(tau/2-t)) :
    1.96*(w+t)-strong + x+y+0.40 ≤ u+v := by
  unfold strong
  linarith

theorem prefix_cost {j k loss U ii jj bonus : ℝ}
    (hj : 1 ≤ j) (hk : 1 ≤ k)
    (budget' : U ≤ j+1)
    (balance : strong*(k-loss)+4*alpha*(j-k)+bonus+2*(jj-ii) ≤ U) :
    (strong-4*alpha)*k+(4*alpha-1)*j-1+bonus+2*jj ≤ 2*ii+strong*loss ∧
    0.0525+bonus+2*jj < 2*ii+strong*loss := by
  have hc : 2.0525 < strong := by unfold strong tau; linarith [pi_gt_d6]
  have hk' := mul_le_mul_of_nonneg_left hk (show 0 ≤ strong-4*alpha by
    linarith [narrow.2.1])
  have hj' := mul_le_mul_of_nonneg_left hj (show 0 ≤ 4*alpha-1 by
    linarith [narrow.1])
  constructor <;> linarith

theorem stretched {x : ℝ} (he : 0.0525 < 2*credit x) :
    2.046 < x := by
  unfold credit at he
  linarith [min_le_left (x-2) (0.63 : ℝ)]

theorem count_edges {j k H U ii : ℝ}
    (hj : 1 ≤ j) (hk : 1 ≤ k)
    (budget' : U ≤ j+1) (cost : ii ≤ 0.3591*H)
    (balance : strong*k+4*alpha*(j-k)-2*ii ≤ U) :
    0.9805*k+0.0716*j-1 < 0.7182*H := by
  have hc : 2.0525 < strong := by unfold strong tau; linarith [pi_gt_d6]
  linarith [mul_lt_mul_of_pos_right (show 0.9805 < strong-4*alpha by
    linarith [narrow.2.1]) (show 0 < k by linarith),
    mul_lt_mul_of_pos_right narrow.1 (show 0 < j by linarith)]

end GroemerDisks.Outer
end
#print axioms GroemerDisks.Outer.narrow
#print axioms GroemerDisks.Outer.merge
#print axioms GroemerDisks.Outer.no_spare
#print axioms GroemerDisks.Outer.budget
#print axioms GroemerDisks.Outer.forbidden_bonus
#print axioms GroemerDisks.Outer.paired
#print axioms GroemerDisks.Outer.double_fan
#print axioms GroemerDisks.Outer.single_fan
#print axioms GroemerDisks.Outer.restored_tip
#print axioms GroemerDisks.Outer.low_endpoint
#print axioms GroemerDisks.Outer.high_endpoint
#print axioms GroemerDisks.Outer.short_price
#print axioms GroemerDisks.Outer.middle_price
#print axioms GroemerDisks.Outer.restored_surplus
#print axioms GroemerDisks.Outer.step
#print axioms GroemerDisks.Outer.telescope
#print axioms GroemerDisks.Outer.obstruction
#print axioms GroemerDisks.Outer.double_chord
#print axioms GroemerDisks.Outer.prefix_cost
#print axioms GroemerDisks.Outer.stretched
#print axioms GroemerDisks.Outer.count_edges
