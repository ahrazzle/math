module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace DiskPerimeters

set_option maxHeartbeats 1500000
open Real Set


/-- If g is half of the supplementary angle, the two-observer distance
formula forces M to be at least g + 30 degrees. -/
theorem pair_spacing {g M v d : ℝ} (hg : 0 ≤ g) (hg' : g ≤ π/3)
    (hd : d=2*cos g) (hM : g ≤ M) (hv : |v| ≤ M-g)
    (hp : 1 ≤ d^2+4*cos M^2-4*d*cos M*cos v) :
    g+π/6 ≤ M := by
  by_contra! h
  have hc : cos (M-g) ≤ cos v := by
    rw [← cos_abs v]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hv
  have hx : 0 ≤ cos M := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith⟩
  have hD : 0 ≤ d := by
    rw [hd]
    have := cos_nonneg_of_mem_Icc (x:=g) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
    linarith
  have ht : 1 ≤ d^2+4*cos M^2-4*d*cos M*cos (M-g) := by
    linarith [mul_le_mul_of_nonneg_left hc (mul_nonneg (by linarith : 0 ≤ 4*d) hx)]
  have he : d^2+4*cos M^2-4*d*cos M*cos (M-g) = 4*sin (M-g)^2 := by
    rw [hd,cos_sub,sin_sub]
    linear_combination -4*cos g^2 * sin_sq_add_cos_sq M - 4*cos M^2 * sin_sq_add_cos_sq g
  have hs := sin_lt_sin_of_lt_of_le_pi_div_two (x:=M-g) (y:=π/6)
    (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith)
  rw [sin_pi_div_six] at hs
  nlinarith [sin_nonneg_of_nonneg_of_le_pi (x:=M-g) (by linarith) (by linarith [pi_pos])]

/-- Sum of the two chord bounds for the decreasing convex viewing function. -/
theorem pair_angles {g a b θ X Y : ℝ} (hθ : 0 ≤ θ)
    (hm : g+π/6 ≤ (a+b)/2)
    (hx : π*X ≤ 2*π*θ - 3*θ*(a-g))
    (hy : π*Y ≤ 2*π*θ - 3*θ*(b-g)) : X+Y ≤ 3*θ := by
  apply le_of_mul_le_mul_left _ pi_pos
  linarith [mul_le_mul_of_nonneg_left hm hθ]

/-- An alternative to convexity of arcsine in the three-observer proof. -/
theorem three_sine {θ t : ℝ} (hθ : π/6 ≤ θ) (ht : 0 ≤ t) (hu : θ+t ≤ π/3) :
    sin θ + sin t ≤ sin (2*θ+2*t-π/6) := by
  have hp := pi_pos
  set u := θ+t-π/6
  have hlo : 0 ≤ u := by unfold u; linarith
  have hhi : u ≤ π/6 := by unfold u; linarith
  have he : sin θ + sin t ≤ sin (π/6) + sin u := by
    rw [sin_add_sin, sin_add_sin (π/6) u, show π/6+u=θ+t by unfold u; ring]
    have h1 := cos_le_cos_of_nonneg_of_le_pi (x := (π/6-u)/2) (y := (θ-t)/2)
      (by linarith) (by linarith) (by unfold u; linarith)
    exact mul_le_mul_of_nonneg_left h1
      (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
  have hi := cos_le_cos_of_nonneg_of_le_pi (x:=u+π/6) (y:=π/3)
    (by linarith) (by linarith) (by linarith)
  rw [cos_pi_div_three] at hi
  have ha := sin_nonneg_of_nonneg_of_le_pi hlo (by linarith)
  have id : sin (π/6+2*u) - sin (π/6) - sin u = sin u * (2*cos (u+π/6)-1) := by
    rw [sin_add,cos_add,cos_two_mul',sin_two_mul,sin_pi_div_six,cos_pi_div_six]
    linear_combination (1/2:ℝ) * sin_sq_add_cos_sq u
  rw [show 2*θ+2*t-π/6 = π/6+2*u by unfold u;ring]
  linarith [mul_nonneg ha (by linarith : 0 ≤ 2*cos (u+π/6)-1)]

theorem three_angles {θ t w X Y Z : ℝ} (hθ : π/6 ≤ θ) (ht : 0 ≤ t)
    (hu : θ+t ≤ π/3) (hv : w ≤ π) (hl : sin (w/2) ≤ sin θ + sin t)
    (hxy : X+Y ≤ π/2-t+2*(θ-π/6)) (hz : Z = w/2-t) :
    X+Y+Z ≤ 4*θ := by
  have : w/2 ≤ 2*θ+2*t-π/6 := by
    by_contra! h
    have := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) h
    linarith [three_sine hθ ht hu]
  linarith


def view (d x : ℝ) := (π-x)/2 + arctan (((d-1)/(d+1))*cot (x/2))

theorem cot_ends {a b : ℝ} (ha : π/3 ≤ a) (ha' : a ≤ 2*π/3)
    (hb : π/3 ≤ b) (hb' : b ≤ 2*π/3) (hs : π ≤ a+b) :
    cot (a/2)+cot (b/2) ≤ 4/√3 := by
  have hp := pi_pos
  have hsin : √3/2 ≤ sin a := by
    rw [← sin_pi_div_three]
    rcases le_total a (π/2) with h|h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h ha
    rw [← sin_pi_sub a]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have sa := sin_pos_of_pos_of_lt_pi (x:=a/2) (by linarith) (by linarith)
  have sb := sin_pos_of_pos_of_lt_pi (x:=b/2) (by linarith) (by linarith)
  have ca := cos_pos_of_mem_Ioo (x:=a/2) ⟨by linarith,by linarith⟩
  have hle : cot (b/2) ≤ sin (a/2)/cos (a/2) := by
    rw [cot_eq_cos_div_sin,div_le_div_iff₀ sb ca]
    have hh := cos_nonpos_of_pi_div_two_le_of_le (x:=b/2+a/2) (by linarith) (by linarith)
    rw [cos_add] at hh
    linarith
  apply (add_le_add_right hle (cot (a/2))).trans
  rw [cot_eq_cos_div_sin, div_add_div _ _ sa.ne' ca.ne',
    div_le_div_iff₀ (mul_pos sa ca) (by positivity)]
  have hd := sin_two_mul (a/2)
  rw [show 2*(a/2)=a by ring] at hd
  linarith [congrArg (fun t => t*√3) (sin_sq_add_cos_sq (a/2))]

theorem two_ends {a b d θ : ℝ} (ha : π/3 ≤ a) (ha' : a ≤ 2*π/3)
    (hb : π/3 ≤ b) (hb' : b ≤ 2*π/3) (hs : π ≤ a+b)
    (hd : 1 ≤ d) (ht : d-1 ≤ √3*(θ-π/6)) :
    view d a + view d b ≤ π - (a+b)/2 + 2*(θ-π/6) := by
  have h := cot_ends ha ha' hb hb' hs
  have hp := pi_pos
  have hk : 0 ≤ (d-1)/(d+1) := div_nonneg (by linarith) (by linarith)
  have cp (x : ℝ) (l : π/3 ≤ x) (u : x ≤ 2*π/3) : 0 ≤ cot (x/2) := by
    rw [cot_eq_cos_div_sin]
    exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have hh : (d-1)/(d+1) * (4/√3) ≤ 2*(θ-π/6) := by
    calc
      _ ≤ ((d-1)/2)*(4/√3) := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)) (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        linarith
  unfold view
  linarith [mul_le_mul_of_nonneg_left h hk, arctan_le_self (mul_nonneg hk (cp a ha ha')),
    arctan_le_self (mul_nonneg hk (cp b hb hb'))]


theorem triple_bound {a b θ w Z : ℝ} (ha : π/3 ≤ a) (ha' : a ≤ 2*π/3)
    (hb : π/3 ≤ b) (hb' : b ≤ 2*π/3) (hs : π ≤ a+b)
    (hθ : π/6 ≤ θ) (hu : θ+((a+b)/2-π/2) ≤ π/3)
    (hv : w ≤ π) (hl : sin (w/2) ≤ sin θ + sin ((a+b)/2-π/2))
    (hz : Z = w/2-((a+b)/2-π/2)) :
    view (2*sin θ) a + view (2*sin θ) b + Z ≤ 4*θ := by
  have hp := pi_pos
  have hd : 1 ≤ 2*sin θ := by
    have h := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hθ
    rw [sin_pi_div_six] at h
    linarith
  have ht : 2*sin θ-1 ≤ √3*(θ-π/6) := by
    have h : sin θ = sin (π/6 + (θ-π/6)) := by congr 1; ring
    rw [h,sin_add,sin_pi_div_six,cos_pi_div_six]
    linarith [cos_le_one (θ-π/6),mul_le_mul_of_nonneg_left
      (sin_le (sub_nonneg.mpr hθ)) (sqrt_nonneg 3)]
  exact three_angles hθ (by linarith) hu hv hl
    (by linarith [two_ends ha ha' hb hb' hs hd ht]) hz

theorem long_edge {e t x y : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t)
    (hw : t < π/3-4*π/9*e) (hd : (x+y)*cos (t/2) ≤ 2+e) :
    x+y ≤ 2+e+t/3 ∧ x+y < 11/4 := by
  have hh := mul_le_mul_of_nonneg_right pi_gt_three.le he
  have ht' : t ≤ π/3 := by linarith
  have h2 : t^2 ≤ 4/3 := by nlinarith [pi_lt_d2]
  have h3 : (2+e)*t ≤ 2.1 := by
    linarith [mul_le_mul_of_nonneg_left ht' he,pi_lt_d2]
  have hu : (2+e)*(1+3*t^2/20) ≤ 2+e+t/3 := by
    linarith [mul_le_mul_of_nonneg_right h3 ht]
  have hl := one_sub_sq_div_two_le_cos (x:=t/2)
  have hpos : 0 < cos (t/2) := by linarith
  have hsec : 1 ≤ (1+3*t^2/20)*cos (t/2) := by
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+3*t^2/20),
      mul_le_mul_of_nonneg_left h2 (sq_nonneg t)]
  have hv : x+y ≤ 2+e+t/3 := by
    apply le_of_mul_le_mul_right _ hpos
    linarith [mul_le_mul_of_nonneg_left hsec (by linarith : 0 ≤ 2+e),
      mul_le_mul_of_nonneg_right hu hpos.le]
  have hg := mul_lt_mul_of_pos_left hw (by norm_num : (0:ℝ)<9)
  have hz : e < 3/4 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h pi_pos.le]
  have hh' := mul_le_mul_of_nonneg_right pi_lt_d2.le (by linarith : 0 ≤ 3-4*e)
  exact ⟨hv,by linarith⟩

theorem split_cover {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : x+y ≤ 11/4) :
    x^2+3*y^2/4 < 4 := by
  have h1 := mul_nonneg (by linarith : 0 ≤ x-1) (by linarith : 0 ≤ 7/4-x)
  have h2 := mul_nonneg (by linarith : 0 ≤ 11/4-x-y) (by linarith : 0 ≤ 11/4-x+y)
  linarith

theorem long_comparison {t e x y T U : ℝ} (he : 0 ≤ e) (h : x+y ≤ 2+e+t/3)
    (hp : T ≤ π/6+(x-1)) (hq : U ≤ π/6+(y-1)) :
    π-t+3*(T+U) ≤ 2*π+(4*π/3)*e := by
  linarith [mul_le_mul_of_nonneg_right pi_gt_three.le he]

theorem three_winding {h p S : ℝ}
    (h1 : 6*π ≤ 4*S) (h2 : S ≤ h*π/6+π/3*(p-h)) :
    (9+h)/2 ≤ p := by
  apply le_of_mul_le_mul_left _ pi_pos
  linarith


/-- The rescaled AM-GM bounds on quadrilateral lengths. -/
theorem quadrilateral_cutoffs {a b d : ℝ} (hd : 1 ≤ d) (hs : a+b ≤ 7)
    (ha0 : 147*27 ≤ (7-2*a)*(7+2*a)^3)
    (hd0 : 147*27 ≤ (7-2*d)*(7+2*d)^3)
    (hp : 147 ≤ ((a+b)*(7-(a+b)))^2) :
    a < 2.1 ∧ 1.3 < d ∧ a+b < 3.86 := by
  have hu : a < 2.1 := by
    by_contra! h
    have ht : 0 ≤ a-2.1 := by linarith
    linarith [pow_nonneg ht 2,pow_nonneg ht 3,pow_nonneg ht 4]
  have hl : 1.3 < d := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_right (by linarith : 1.3-d ≤ 0.3) (sq_nonneg (1.3-d))
    linarith [sq_nonneg (1.3-d),sq_nonneg ((1.3-d)^2)]
  refine ⟨hu,hl,?_⟩
  by_contra! h
  have hb : (a+b)*(7-(a+b)) ≤ 3.86*3.14 := by nlinarith
  have hpos := mul_nonneg (by linarith : 0 ≤ a+b) (sub_nonneg.mpr hs)
  nlinarith

theorem majorization {a b c d : ℝ} (h : a+b+c+d=7) (hab : a+b ≤ 3.86)
    (hbc : c ≤ b) (hd : 1.30 ≤ d) :
    (a ≤ 2 → a+b+c ≤ 2+1.86+1.84) ∧
    (2 ≤ a → b ≤ 1.86-(a-2) ∧ b+c ≤ 1.86-(a-2)+1.84 ∧
       b+c ≤ 2*(1.86-(a-2))) := by
  constructor
  · intro; linarith
  intro
  exact ⟨by linarith,by linarith,by linarith⟩


/-- Spacing in the outer annulus at cosine c. Here B = R - 1/R. -/
theorem sector_spacing {B R c x y : ℝ} (hb : R*(R-B)=1)
    (hc : 2*c*R=R+B) (hc0 : 0 ≤ c) (hx : B ≤ x) (hx' : x ≤ R)
    (hy : B ≤ y) (hy' : y ≤ R) : x^2+y^2-2*c*x*y ≤ 1 := by
  have hu : 0 ≤ x+R-2*c*y := by
    linarith [mul_le_mul_of_nonneg_left hy' hc0]
  linarith [mul_nonneg (sub_nonneg.mpr hx') hu, mul_nonneg (sub_nonneg.mpr hy')
    (sub_nonneg.mpr hy), congrArg (fun v : ℝ => v*y) hc]

/-- The upper cap lies in the closed unit disk at the left foot. -/
theorem cap_chord {d K x y y₀ : ℝ} (hd : 2 ≤ d) (hk : 0 ≤ K)
    (hy : y₀ ≤ y) (hx : x ≤ (d+1)/2) (he : 2*K*y₀=(d-2)*(d+1)/2)
    (hc : x^2+y^2 ≤ d*x-2*K*y) : (x-1)^2+y^2 ≤ 1 := by
  linarith [mul_le_mul_of_nonneg_left hy hk, mul_le_mul_of_nonneg_left hx
    (sub_nonneg.mpr hd)]

/-- Coverage at one end of the splitting triangle. C and G are cosines. -/
theorem split_nine {x y d Z C G : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Z) (hy : 1 ≤ y)
    (hd : 0 < d) (hc : 0 < C) (hz : (d-2)*Z < 2*C)
    (hg : d*G=x+y*C) : x < 2*G := by
  apply lt_of_mul_lt_mul_left _ hd.le
  rcases le_total d 2 with h|h
  · linarith [mul_le_mul_of_nonneg_right h hx, mul_le_mul_of_nonneg_right hy hc.le]
  linarith [mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right hy hc.le]

/-- Radian estimate near d = 2, after the angle count and derivative bound. -/
theorem final_knot {z t Z f : ℝ} (hz : 0 ≤ z) (hs : z ≤ 0.02)
    (ht : 0 < t) (ht' : t ≤ 0.51) (h : z ≤ t^2/4)
    (hu : Z-1 ≤ 0.26*t^2) (hf : f ≤ 0.61*(Z-1)) :
    5*f+π/180*448*z < t := by
  have hi : z ≤ 0.071*t := by
    by_contra! h'
    nlinarith [mul_le_mul_of_nonneg_right hs hz]
  linarith [mul_le_mul_of_nonneg_right pi_lt_d2.le hz,
    mul_le_mul_of_nonneg_left ht' ht.le]

def bonus (r u : ℝ) := max 0 (min 1 u-r)

/-- The high-slope part of the broken-line majorant is used on at most k
    effective intervals. This controls even arbitrarily many boundary lengths. -/
theorem bonus_sum {ι : Type} [Fintype ι] (u : ι → ℝ) (k : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hu : ∀ i, 0 ≤ u i)
    (hs : ∑ i, u i < k+r) : ∑ i, bonus r (u i) ≤ k*(1-r) := by
  classical
  let A := Finset.univ.filter (fun i => r < u i)
  have he (v : ℝ) : (∑ i, if r < u i then v else 0) = (A.card : ℝ)*v := by
    simp [← Finset.sum_filter, A]
  by_cases h : A.card ≤ k
  · have h' : (A.card : ℝ) ≤ k := by exact_mod_cast h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hr'))
    rw [← he]
    apply Finset.sum_le_sum
    intro i _
    unfold bonus
    split
    · exact max_le (by linarith) (by linarith [min_le_left (1:ℝ) (u i)])
    · rename_i hi
      exact max_le le_rfl (by linarith [min_le_right (1:ℝ) (u i)])
  have h' : (k : ℝ)+1 ≤ A.card := by exact_mod_cast Nat.lt_of_not_ge h
  have hi : ∑ i, bonus r (u i) ≤ ∑ i, (u i - if r < u i then r else 0) := by
    apply Finset.sum_le_sum
    intro i _
    unfold bonus
    split
    · rename_i h1
      exact max_le (by linarith) (by linarith [min_le_right (1:ℝ) (u i)])
    · exact max_le (by linarith [hu i]) (by linarith [min_le_right (1:ℝ) (u i)])
  rw [Finset.sum_sub_distrib, he] at hi
  linarith [mul_le_mul_of_nonneg_right h' hr]

/-- For nine centers: the side majorant (4), the winding sum and separated
    lengths imply the desired perimeter. The side majorant is a hypothesis. -/
theorem nine_turns {ι : Type} [Fintype ι] (d S : ι → ℝ) (m : ℕ)
    (hm : 3 ≤ m) (hm' : m ≤ 5) (hn : Fintype.card ι + m = 9)
    (hd : ∀ i, 1 ≤ d i)
    (hw : 360*(m:ℝ) ≤ ∑ i, S i)
    (side : ∀ i, S i ≤ 30*((m:ℝ)+1) + 30*(m+1)/(√3-1)*(d i-1) +
      (120/(2-√3)-30*(m+1)/(√3-1))*bonus (√3-1) (d i-1)) :
    6+√3 ≤ ∑ i, d i := by
  by_contra! hp
  have h3 := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hl : (1.7:ℝ) < √3 := by nlinarith [sqrt_nonneg 3]
  have hr : √3 < (1.8:ℝ) := by nlinarith
  have h0 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m:ℝ) ≤ 5 := by exact_mod_cast hm'
  have hn' : (Fintype.card ι : ℝ)+m=9 := by exact_mod_cast hn
  let a : ℝ := 30*(m+1)/(√3-1)
  let b : ℝ := 120/(2-√3)
  have ha : a*(√3-1)=30*(m+1) := div_mul_cancel₀ _ (by linarith)
  have hb : b*(2-√3)=120 := div_mul_cancel₀ _ (by linarith)
  have ha0 : 0 < a := pos_of_mul_pos_left (by rw [ha]; linarith) (by linarith)
  have hac : a < 300 := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ √3-1)
    linarith
  have hbc : 300 < b := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ 2-√3)
    linarith
  have hk : ((m-2:ℕ):ℝ)=(m:ℝ)-2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hd' : ∑ i, (d i-1) < (m:ℝ)-2+(√3-1) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hq := bonus_sum (fun i => d i-1) (m-2) (r:=√3-1) (by linarith) (by linarith)
    (fun i => sub_nonneg.mpr (hd i)) (by rw [hk]; exact hd')
  rw [hk] at hq
  have ht : 360*(m:ℝ) ≤ ∑ i, (30*((m:ℝ)+1) + a*(d i-1) +
      (b-a)*bonus (√3-1) (d i-1)) := hw.trans (Finset.sum_le_sum (fun i _ => side i))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at ht
  linarith [mul_lt_mul_of_pos_left hd' ha0, mul_le_mul_of_nonneg_left hq
    (by linarith : 0 ≤ b-a), congrArg (fun v : ℝ => v*(m+1)) hn',
    congrArg (fun v : ℝ => v*((m:ℝ)-2)) hb, congrArg (fun v : ℝ => v*((m:ℝ)-2)) ha]

/-- A uniform affine consequence of the sharper side bound. -/
theorem affine_side {r a b u : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hab : a ≤ b) (hu : 0 ≤ u) :
    a*u + (b-a)*bonus r u ≤ (a*r+b*(1-r))*u := by
  have h : bonus r u ≤ (1-r)*u := by
    unfold bonus
    refine max_le (mul_nonneg (sub_nonneg.mpr hr') hu) ?_
    rcases le_total 1 u with h|h
    · rw [min_eq_left h]
      exact le_mul_of_one_le_right (sub_nonneg.mpr hr') h
    rw [min_eq_right h]
    linarith [mul_le_mul_of_nonneg_left h hr]
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)]

/-- For ten centers the linear majorant suffices, with no integer rounding. -/
theorem ten_turns {ι : Type} [Fintype ι] (d S : ι → ℝ) (m : ℕ)
    (hn : Fintype.card ι + m = 10)
    (hw : 360*(m:ℝ) ≤ ∑ i, S i)
    (side : ∀ i, S i ≤ 30*((m:ℝ)+1) + 30*(m+5)*(d i-1)) :
    8 ≤ ∑ i, d i := by
  have hn' : (Fintype.card ι : ℝ)+m=10 := by exact_mod_cast hn
  have ht : 360*(m:ℝ) ≤ ∑ i, (30*((m:ℝ)+1) + 30*(m+5)*(d i-1)) :=
    hw.trans (Finset.sum_le_sum (fun i _ => side i))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 30*(m+5) by positivity)
  linarith

end DiskPerimeters
end

