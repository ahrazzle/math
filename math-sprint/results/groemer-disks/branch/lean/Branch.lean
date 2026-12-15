module
public import Endpoint

@[expose] public section
noncomputable section
namespace GroemerDisks.Branch
open Real Notch
set_option maxHeartbeats 4500000

def top : ℝ := 1.37
def slope : ℝ := 2*top-√3
def cut (ρ : ℝ) := √3-ρ*(4-2*√3)
def w : ℝ := cut top
def profile137 (v : ℝ) := 2*sin v-4*top*(1-cos (v/2))

theorem rt3 : (1.732050807:ℝ)<√3 ∧ (√3:ℝ)<1.732051 := by
  constructor <;> nlinarith [rt3_bounds.1,rt3_sq]

theorem numbers : critical < top ∧ 1 < slope ∧ slope < 1.008 ∧
    0.99787 < w ∧ w < 0.99788 := by
  unfold w cut slope top critical
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [rt3.1,rt3.2]

theorem at_corner : cut critical=1 := by
  unfold cut critical
  linarith [rt3_sq]

theorem third : profile137 (π/3)=w := by
  unfold profile137 w cut
  rw [show π/3/2=π/6 by ring,sin_pi_div_three,cos_pi_div_six]
  ring

theorem half : 0.39494 < profile137 (π/2) := by
  have h : (1.414213:ℝ)<√2 := by nlinarith [rt2_sq,rt2_bounds.1]
  unfold profile137 top
  rw [show π/2/2=π/4 by ring,sin_pi_div_two,cos_pi_div_four]
  linarith

theorem chord137 {x y a b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/2)
    (hy : 0 ≤ y) (hy' : y ≤ π/2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=1) : a*profile137 x+b*profile137 y ≤ profile137 (a*x+b*y) := by
  have hp := pi_pos
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show x ∈ Set.Icc (0:ℝ) π from ⟨hx,by linarith⟩)
    (show y ∈ Set.Icc (0:ℝ) π from ⟨hy,by linarith⟩) ha hb hs
  have h' := strictConcaveOn_cos_Icc.concaveOn.2
    (show x/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
    (show y/2 ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩) ha hb hs
  simp only [smul_eq_mul] at h h'
  rw [show a*(x/2)+b*(y/2)=(a*x+b*y)/2 by ring] at h'
  unfold profile137
  linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ top by unfold top; norm_num),
    congrArg (fun t => top*t) hs]


theorem small {v : ℝ} (hv : 0 ≤ v) (hu : scale*v ≤ 1) :
    w*(scale*v) ≤ profile137 v := by
  have hp := pi_pos
  have h := chord137 (x:=0) le_rfl (by linarith) (y:=π/3) (by linarith)
    (by linarith) (sub_nonneg.mpr hu) (mul_nonneg scale_pos.le hv) (by ring)
  rw [mul_zero,zero_add,rescale,third,show profile137 0=0 by simp [profile137]] at h
  linarith

theorem large {v : ℝ} (hu : 1 ≤ scale*v) (hv : scale*v ≤ 1.5) :
    0.39494 < profile137 v ∧ w-1.206*(scale*v-1) ≤ profile137 v := by
  have hp := pi_pos
  have hw := numbers.2.2.2
  have ht := chord137 (x:=π/3) (by linarith) (by linarith) (y:=π/2) (by linarith) le_rfl
    (show 0 ≤ 3-2*(scale*v) by linarith) (show 0 ≤ 2*(scale*v-1) by linarith) (by ring)
  rw [third,show (3-2*(scale*v))*(π/3)+2*(scale*v-1)*(π/2) = v by linarith [rescale v]] at ht
  have hl := mul_le_mul_of_nonneg_left half.le (show 0 ≤ 2*(scale*v-1) by linarith)
  have hs := mul_le_mul_of_nonneg_left hw.1.le (show 0 ≤ 3-2*(scale*v) by linarith)
  have hb := mul_le_mul_of_nonneg_right hw.2.le (show 0 ≤ 2*(scale*v-1) by linarith)
  refine ⟨?_, by linarith⟩
  rcases hv.eq_or_lt with he | h
  · rw [he] at ht; linarith [half]
  linarith

def fee (f : Face) := f.area-top*f.stretch
variable (f : Face)

theorem basic (hx : π/2 ≤ f.x) : f.factor*profile137 (π-f.x) ≤ fee f := by
  have hh : f.stretch ≤ f.b*f.c*(1-cos ((π-f.x)/2)) := by
    unfold Face.stretch
    linarith [f.base hx,mul_nonneg (show 0 ≤ f.b*f.c-(f.b+f.c) by nlinarith [f.b2,f.c2])
      (sub_nonneg.mpr (cos_le_one ((π-f.x)/2)))]
  unfold Face.factor profile137 fee Face.area
  rw [sin_pi_sub]
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ top by unfold top; norm_num)]

theorem low_price (hx : π/2 ≤ f.x) (hu : f.span ≤ 1) :
    f.factor*(w*f.span) ≤ fee f ∧ w*f.span ≤ fee f := by
  have h := (mul_le_mul_of_nonneg_left (small (sub_nonneg.mpr f.xpi.le) hu)
    (show 0 ≤ f.factor by linarith [f.factor_ge])).trans (basic f hx)
  change f.factor*(w*f.span) ≤ fee f at h
  exact ⟨h,by linarith [mul_le_mul_of_nonneg_right f.factor_ge (mul_nonneg (show 0 ≤ w by linarith [numbers.2.2.2.1]) f.span_pos.le)]⟩

theorem high_price (hx : π/2 ≤ f.x) (hu : 1 ≤ f.span) :
    0.39494*f.factor < fee f ∧ 0.39494 < fee f ∧
    w-1.206*(f.span-1) ≤ fee f ∧
    f.factor*(w-1.206*(f.span-1)) ≤ fee f := by
  obtain ⟨ha,hb⟩ := large (v:=π-f.x) hu (f.span_max hx)
  have hp : 0 < f.factor := by linarith [f.factor_ge]
  have ht := basic f hx
  change w-1.206*(f.span-1) ≤ profile137 (π-f.x) at hb
  have hh := mul_lt_mul_of_pos_left ha hp
  refine ⟨by linarith,by linarith [f.factor_ge],?_,(mul_le_mul_of_nonneg_left hb hp.le).trans ht⟩
  linarith [mul_le_mul_of_nonneg_right f.factor_ge (show 0 ≤ profile137 (π-f.x) by linarith)]

theorem fee_pos (hx : π/2 ≤ f.x) : 0 < fee f := by
  rcases le_total f.span 1 with h|h
  · exact lt_of_lt_of_le (mul_pos (by linarith [numbers.2.2.2.1]) f.span_pos) (low_price f hx h).2
  linarith [(high_price f hx h).2.1]

theorem growth (hx : π/2 ≤ f.x) (hu : 1 ≤ f.span) (hc : fee f < 0.44) :
    0.56 ≤ scale*f.z := by
  have h := high_price f hx hu
  have hs : 1.46 < f.span := by linarith [h.2.2.1,numbers.2.2.2.1]
  have hk : f.factor < 1.12 := by linarith [h.1]
  unfold Face.factor at hk
  have hb : f.b < 2.24 := by nlinarith [f.c2,f.b2]
  by_contra! hz
  have hz' : f.z < 0.59 := by
    linarith [rescale f.z,mul_lt_mul_of_pos_right hz pi_pos,pi_lt_d2]
  have hy : π/4 ≤ f.y := by
    unfold Face.span at hs
    have ht := mul_lt_mul_of_pos_right hs pi_pos
    linarith [rescale (π-f.x),f.sum,pi_pos,mul_lt_mul_of_pos_right hz pi_pos,rescale f.z]
  have hsin := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos] : -(π/2) ≤ π/4) f.yacute.le hy
  rw [sin_pi_div_four] at hsin
  have hby := mul_le_mul_of_nonneg_left (show 0.707 ≤ sin f.y by linarith [rt2_bounds.1]) f.hd.le
  have hcz := mul_le_mul_of_nonneg_left (show sin f.z ≤ 0.59 by linarith [sin_le f.hz.le]) f.hd.le
  unfold Face.b at hb
  linarith [f.short]


def totalFees (fs : List Face) := (fs.map fee).sum

theorem fees_eq (fs : List Face) : trimPay top fs = totalFees fs := by
  induction fs with
  | nil => simp [trimPay,areaSum,stretchSum,totalFees]
  | cons f fs ih =>
    simp only [trimPay,areaSum,stretchSum,totalFees,List.map_cons,List.sum_cons,fee] at *
    linarith

theorem budget137 {fs : List Face} (hw : wide fs) :
    0 ≤ totalFees fs ∧ (totalFees fs ≤ 0 → fs=[]) ∧
    (totalFees fs ≤ 0.315 → 0.997*widths fs ≤ totalFees fs) ∧
    ∀ t ∈ fs, fee t ≤ totalFees fs := by
  induction fs with
  | nil => simp [totalFees,widths]
  | cons f fs ih =>
    have hx := hw f List.mem_cons_self
    obtain ⟨hp,_,hm,ht⟩ := ih (fun t h => hw t (List.mem_cons_of_mem _ h))
    have hf := fee_pos f hx
    rw [show totalFees (f::fs)=fee f+totalFees fs by simp [totalFees],
        show widths (f::fs)=f.span+widths fs by simp [widths]]
    refine ⟨by linarith,fun _ => by exfalso; linarith,fun h => ?_,fun t h => ?_⟩
    · have hu : f.span ≤ 1 := by
        by_contra! he
        linarith [(high_price f hx he.le).2.1]
      have hsmall := mul_le_mul_of_nonneg_right numbers.2.2.2.1.le f.span_pos.le
      linarith [(low_price f hx hu).2,hm (by linarith)]
    rcases List.mem_cons.mp h with rfl|he
    · linarith
    linarith [ht t he]

structure AngleData (m : ℕ) (u g E : ℝ) : Prop where
  count : 4 ≤ m
  nonneg : 0 ≤ E
  coarse : 4*alpha*((m:ℝ)-3-u+g) ≤ E
  fine : E ≤ 0.603 → 1.21*|(m:ℝ)-3-u+g| ≤ E

theorem expensive {f : Face} {fs : List Face} {g E : ℝ} {m : ℕ}
    (h : History f fs g) (ha : AngleData m f.span g E)
    (ht : E+fee f+totalFees fs ≤ w) (hu : 1 < f.span) : False := by
  obtain ⟨hs,_,hw,hh⟩ := budget137 h.other
  obtain ⟨hf,hc,hl,hf'⟩ := high_price f h.created hu.le
  have he := ha.nonneg
  have hup := numbers.2.2.2.2
  have hlo := numbers.2.2.2.1
  have hb := ha.fine (by linarith)
  have hp := h.lower
  have hn : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast ha.count
  have h1 := le_abs_self ((m:ℝ)-3-f.span+g)
  have h2 := neg_le_abs ((m:ℝ)-3-f.span+g)
  have hm : m=4 := by
    by_contra h5
    have h5' : (5:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 5 ≤ m by have := ha.count; omega)
    linarith [f.span_max h.created]
  have hm' : (m:ℝ)=4 := by exact_mod_cast hm
  have hg : 0 < g := by by_contra! hz; linarith
  obtain ⟨t,hmem,hleg,hgrow⟩ := h.first hg
  have htx := h.other t hmem
  have hv := hh t hmem
  have hleg' := f.leg_cost hleg
  rcases le_total t.span 1 with hz|hz
  · have hk : 1.732 < f.factor := by linarith [t.base3 htx hz,rt3_bounds.1]
    have hu' : 1.34 < f.span := by
      by_contra! hu'
      have hi := mul_le_mul_of_nonneg_left (show 0.587 ≤ w-1.206*(f.span-1) by linarith)
        (show 0 ≤ f.factor by linarith)
      linarith
    have hd := hw (by linarith)
    linarith [h.upper]
  have hk : 1.414 < f.factor := by linarith [t.base2 htx,rt2_bounds.1]
  have ht' : fee t < 0.44 := by linarith
  have hz' := growth t htx hz ht'
  linarith [f.span_max h.created,(high_price t htx hz).2.1]

theorem equality {f : Face} {fs : List Face} {g E : ℝ} {m : ℕ}
    (h : History f fs g) (ha : AngleData m f.span g E)
    (ht : E+trimPay top (f::fs) ≤ w) :
    E=0 ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2 ∧ g=0 ∧ fs=[] ∧ m=4 ∧
    trimPay top (f::fs)=w := by
  have ht' : trimPay top (f::fs)=fee f+totalFees fs := by rw [fees_eq];simp [totalFees]
  rw [ht'] at ht ⊢
  rcases le_or_gt f.span 1 with hu|hu
  · obtain ⟨hs,hz,_,_⟩ := budget137 h.other
    obtain ⟨hf,hf'⟩ := low_price f h.created hu
    have hp := h.lower
    have hn : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast ha.count
    have hl : 1.06*((m:ℝ)-3-f.span+g) ≤ E :=
      (mul_le_mul_of_nonneg_right (show 1.06 ≤ 4*alpha by unfold alpha; linarith [rt3_bounds.2])
        (show 0 ≤ (m:ℝ)-3-f.span+g by linarith)).trans ha.coarse
    have hs' := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-w by linarith [numbers.2.2.2.2])
    have hv : f.span=1 := by linarith
    have hm : (m:ℝ)=4 := by linarith
    have hx : f.x=2*π/3 := by
      have hr := rescale (π-f.x)
      unfold Face.span at hv
      rw [hv] at hr
      linarith
    rw [hv,mul_one] at hf hf'
    have hk : f.factor ≤ 1 := by
      apply le_of_mul_le_mul_right _ (show 0 < w by linarith [numbers.2.2.2.1])
      linarith
    unfold Face.factor at hk
    have hb : f.b=2 := by nlinarith [f.c2,f.b2]
    exact ⟨by linarith,hx,hb,by linarith [f.cb,f.c2],by linarith,hz (by linarith),
      by exact_mod_cast hm,by linarith⟩
  exact (expensive h ha (by linarith) hu).elim

structure Fan137 (cuts : List Face) (E : ℝ) (m : ℕ) (d : ℝ) : Prop where
  count : 4 ≤ m
  trace : Trace cuts d
  coarse : 4*alpha*((m:ℝ)-3+d) ≤ E
  fine : E ≤ 0.603 → 1.16*(π/3)*|(m:ℝ)-3+d| ≤ E

theorem Fan137.rigid {cuts E m d} (h : Fan137 cuts E m d) (hw : wide cuts)
    (he : 0 ≤ E) (ht : E+trimPay top cuts ≤ w) :
    E=0 ∧ m=4 ∧ d= -1 ∧ trimPay top cuts=w ∧
    ∃ f, cuts=[f] ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2 := by
  have ha := h.coarse
  have hn : (4:ℝ) ≤ m := by exact_mod_cast h.count
  rcases h.trace with hg|⟨f,fs,g,hp,hs,hg⟩
  · have hb := mul_le_mul_of_nonneg_left (show 1 ≤ (m:ℝ)-3+d by linarith)
      (show 0 ≤ 4*alpha by linarith [alpha_pos])
    rw [fees_eq] at ht
    unfold alpha at ha hb
    exfalso
    linarith [(budget137 hw).1,numbers.2.2.2.2,rt3_bounds.2]
  have hm : wide (f::fs) := fun t hh => hw t (hp.mem_iff.mpr hh)
  have hh : History f fs g := ⟨hm f List.mem_cons_self,
    fun t hh => hm t (List.mem_cons_of_mem _ hh),hs.bounds.1,hs.bounds.2.1,hs.bounds.2.2⟩
  have hc : AngleData m f.span g E := by
    have hi : (m:ℝ)-3-f.span+g=(m:ℝ)-3+d := by linarith
    refine ⟨h.count,he,by rw [hi]; exact ha,fun hx => ?_⟩
    rw [hi]
    exact (mul_le_mul_of_nonneg_right (show 1.21 ≤ 1.16*(π/3) by linarith [pi_gt_d2])
      (abs_nonneg _)).trans (h.fine hx)
  have hb : trimPay top cuts=trimPay top (f::fs) := by
    rw [fees_eq,fees_eq]; exact (hp.map fee).sum_eq
  rw [hb] at ht ⊢
  obtain ⟨h0,hx,hb',hc',hg',hf,hm',ht'⟩ := equality hh hc ht
  have hu : f.span=1 := by unfold Face.span;rw [hx];linarith [scale_pi]
  rw [hf] at hp
  exact ⟨h0,hm',by linarith,ht',f,List.perm_singleton.mp hp,hx,hb',hc'⟩


open Endpoint

/-- Combinatorial alternatives for short walks after paying all cuts.
A restored triangle increases the step deficit by one and its cost by slope. -/
inductive Payment (E j : ℝ) : Prop where
  | unit (v : Match E (0.963*tau*(j+1)) 0)
  | root (k : ℝ) (hk : 1 ≤ k) (hj : k ≤ j)
      (v : Match E (1.92*tau*k+1.022*tau*(j-k)) 0)
  | several (m : ℝ) (hm : 2 ≤ m)
      (v : Match E (1.022*tau*j+1.4*tau*m) (0.988*m))
  | reserve (v : Match E (1.022*tau*j+0.94) 0)
  | many (k h : ℝ) (hk : 2 ≤ k) (hh : h ≤ k) (hj : k ≤ j)
      (v : Match E (1.96*tau*k+1.022*tau*(j-k)) (0.516*h))
  | simple (v : Match E (1.96*tau+1.022*tau*(j-1)) 0)
  | marked (hj : 2 ≤ j) (v : Match E (2.7*tau+1.022*tau*(j-1)) (2*0.441))

theorem prices : slope+0.0004 < 0.963*tau ∧ slope+0.062 < 1.022*tau ∧
    slope+1.002 < 1.92*tau ∧ 0.478 < 1.4*tau-0.988 ∧
    slope+0.52 < 1.96*tau-0.516 ∧ 2*slope+w+0.0015 < 2.7*tau+1.022*tau-0.882 := by
  have ht : (1.04716:ℝ) < tau := Endpoint.constants.1
  have h := numbers.2.2.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith [numbers.2.2.2.2]

theorem over {E j : ℝ} (hj : 1 ≤ j) (hp : Payment E j) : slope*j+w+0.0015 < E := by
  obtain ⟨hs,hl,hc,ha,hh,hm⟩ := prices
  have hw := numbers.2.2.2.2
  have hx := numbers.2.1
  cases hp with
  | unit v =>
    have h := mul_lt_mul_of_pos_right hs (show 0 < j+1 by linarith)
    linarith [cancel v]
  | root k hk hjk v =>
    have h := mul_lt_mul_of_pos_right hc (show 0 < k by linarith)
    have h' := mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr hjk)
    linarith [cancel v]
  | several m h v =>
    have h1 := mul_lt_mul_of_pos_right ha (show 0 < m by linarith)
    have h2 := mul_lt_mul_of_pos_right hl (show 0 < j by linarith)
    linarith [cancel v]
  | reserve v =>
    have h := mul_lt_mul_of_pos_right hl (show 0 < j by linarith)
    linarith [cancel v]
  | many k r hk hr hjk v =>
    have h1 := mul_lt_mul_of_pos_right hh (show 0 < k by linarith)
    have h2 := mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr hjk)
    linarith [cancel v]
  | simple v =>
    have h := mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr hj)
    have ht : (0:ℝ) < tau := by linarith [Endpoint.constants.1]
    linarith [cancel v]
  | marked h v =>
    have ht := mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr h)
    linarith [cancel v]

theorem restoration {E j : ℝ} (hj : 1 ≤ j)
    (hp : Payment E j ∨ Payment (E+slope) (j+1)) : slope*j+w+0.0015 < E := by
  rcases hp with h|h
  · exact over hj h
  linarith [over (by linarith : 1 ≤ j+1) h]

variable {n : ℕ} (m : Mesh n)
def benchmark (n : ℕ) (ρ : ℝ) := target n (threshold n) ρ+cut ρ
def energy (ρ : ℝ) := m.retained ρ+trimPay ρ m.removed
def deficit := (threshold n:ℝ)-m.b

def HasPayments (ρ : ℝ) := m.b < threshold n → m.A+ρ*m.P ≤ benchmark n ρ+0.0015 →
    Payment (energy m ρ) (deficit m) ∨ Payment (energy m ρ+slope) (deficit m+1)

def HasSector := m.b=threshold n → m.retained 1+trimPay top m.removed ≤ w →
    ∃ k d, Fan137 m.removed (m.retained 1) k d

theorem split : m.A+top*m.P-benchmark n top=energy m top-slope*deficit m-w := by
  rw [m.split_cost]
  unfold benchmark target energy Mesh.retained slope deficit w
  ring

theorem short_walk {ρ : ℝ} (hu : ρ ≤ top) (hp : HasPayments m ρ)
    (hb : m.b < threshold n) : benchmark n ρ+0.0015 < m.A+ρ*m.P := by
  by_contra! he
  have hj : (m.b:ℝ)+1 ≤ threshold n := by exact_mod_cast hb
  have hd : 1 ≤ deficit m := by unfold deficit; linarith
  have h := restoration hd (hp hb he)
  have h1 : 0 ≤ (top-ρ)*(2*deficit m-(4-2*√3)) :=
    mul_nonneg (sub_nonneg.mpr hu) (by linarith [rt3.1])
  have h2 : m.A+ρ*m.P-benchmark n ρ=energy m ρ-(2*ρ-√3)*deficit m-cut ρ := by
    rw [m.split_cost]
    unfold benchmark target energy Mesh.retained deficit
    ring
  unfold slope w cut at h
  unfold cut at h2
  linarith only [h,h1,h2,he]

theorem cut_price {f : Face} (ha : f.x=2*π/3) (hb : f.b=2) (hc : f.c=2) (ρ : ℝ) :
    trimPay ρ [f]=cut ρ := by
  have hx : f.x=π-π/3 := by rw [ha];ring
  have h := f.coslaw
  rw [hb,hc,hx,cos_pi_sub,cos_pi_div_three] at h
  have hl : f.a=2*√3 := by nlinarith [f.a2,rt3_bounds.1,rt3_sq]
  simp only [trimPay,areaSum,stretchSum,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Face.area,Face.stretch,hx,hb,hc,hl,sin_pi_sub,sin_pi_div_three,cut]
  ring

theorem corner_price (hh : Endpoint.Corner m) (ρ : ℝ) :
    m.A+ρ*m.P=benchmark n ρ := by
  obtain ⟨hb,hr,f,hf,ha,hb',hc⟩ := hh
  have he := m.retained_nonneg crit_range.1.le
  have hz : m.retained 1=0 := by linarith [he.1,he.2]
  unfold Mesh.retained at hr hz
  have hw : m.rimExcess=0 := by
    have ht : (critical-1)*m.rimExcess=0 := by linarith
    exact (mul_eq_zero.mp ht).resolve_left (by linarith [crit_range.1])
  rw [m.split_cost,hf,cut_price ha hb' hc,hb,hw]
  unfold benchmark
  rw [hw] at hz
  linarith

theorem at_top (hp : HasPayments m top) (hf : HasSector m) :
    benchmark n top ≤ m.A+top*m.P ∧
    (m.A+top*m.P=benchmark n top ↔ Endpoint.Corner m) := by
  have h1 : (1:ℝ) ≤ top := by unfold top; norm_num
  have he := m.retained_nonneg h1
  have ht := m.cuts.positive h1 (by unfold top; norm_num)
  have hu : m.A+top*m.P ≤ benchmark n top → Endpoint.Corner m := by
    intro hu
    have hw := split m
    have hb : m.b=threshold n := by
      rcases lt_trichotomy m.b (threshold n) with h|h|h
      · exfalso; linarith [short_walk m le_rfl hp h]
      · exact h
      have hn : (threshold n:ℝ)+1 ≤ m.b := by exact_mod_cast h
      have hl : slope*deficit m ≤ slope*(-1) :=
        mul_le_mul_of_nonneg_left (by unfold deficit;linarith) (by linarith [numbers.2.1])
      unfold energy at hw
      linarith [numbers.2.1,numbers.2.2.2.2,he.1,he.2,ht.1]
    have hz : deficit m=0 := by simp [deficit,hb]
    rw [hz,mul_zero] at hw
    unfold energy at hw
    have hs : m.retained 1+trimPay top m.removed ≤ w := by linarith [he.2]
    obtain ⟨k,d,h⟩ := hf hb hs
    obtain ⟨h0,_,_,hc,hh⟩ := h.rigid m.cuts.wide he.1 hs
    have hc' := m.retained_nonneg crit_range.1.le
    have hm := mul_le_mul_of_nonneg_right (sub_nonneg.mpr numbers.1.le)
      (show 0 ≤ m.rimExcess from sub_nonneg.mpr (border_min m.paved.lengths).1)
    refine ⟨hb,?_,hh⟩
    unfold Mesh.retained at *
    linarith [hc'.2]
  refine ⟨?_,fun h => hu h.le,fun h => corner_price m h top⟩
  rcases le_or_gt (m.A+top*m.P) (benchmark n top) with h|h
  · exact (corner_price m (hu h) top).ge
  exact h.le

theorem at_R (hx : Exceptional n (threshold n)) (hi : HasPayments m critical)
    (hf : m.HasFan) : benchmark n critical ≤ m.A+critical*m.P := by
  rcases lt_trichotomy m.b (threshold n) with hb|hb|hb
  · linarith [short_walk m numbers.1.le hi hb]
  · have h := (m.missing_step hx hb hf).1
    have hs : bestSteps n=threshold n+1 := by rw [bestSteps,ite_eq_left hx]
    rw [hs] at h
    unfold benchmark
    rw [at_corner]
    unfold target critical at *
    push_cast at h
    linarith
  have hs : (threshold n:ℝ)+1 ≤ m.b := by exact_mod_cast hb
  have he := m.retained_nonneg crit_range.1.le
  have ht := m.cuts.positive crit_range.1.le (show critical ≤ 1.41 by linarith [crit_range.2])
  rw [m.split_cost]
  unfold benchmark
  rw [at_corner]
  unfold Mesh.retained at he
  unfold target critical at *
  linarith [he.1,he.2,ht.1]

theorem interval (hx : Exceptional n (threshold n))
    (hi : HasPayments m critical) (h0 : m.HasFan) (hp : HasPayments m top) (hf : HasSector m)
    {ρ : ℝ} (hR : critical < ρ) (ht : ρ ≤ top) :
    benchmark n ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=benchmark n ρ ↔ Endpoint.Corner m) := by
  have hr := at_R m hx hi h0
  by_cases e : Endpoint.Corner m
  · exact ⟨(corner_price m e ρ).ge,fun _ => e,fun _ => corner_price m e ρ⟩
  have h := at_top m hp hf
  have hh : benchmark n top < m.A+top*m.P :=
    lt_of_le_of_ne h.1 (fun he => e (h.2.mp he.symm))
  have hi' := mul_lt_mul_of_pos_left hh (sub_pos.mpr hR)
  have hj := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ht)
  have hs : benchmark n ρ < m.A+ρ*m.P := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr numbers.1.le)
    unfold benchmark target cut at hi' hj ⊢
    linarith only [hi',hj]
  exact ⟨hs.le,fun he => False.elim (hs.ne' he),fun ec => False.elim (e ec)⟩

end GroemerDisks.Branch
end
#print axioms GroemerDisks.Branch.rt3
#print axioms GroemerDisks.Branch.numbers
#print axioms GroemerDisks.Branch.at_corner
#print axioms GroemerDisks.Branch.third
#print axioms GroemerDisks.Branch.half
#print axioms GroemerDisks.Branch.chord137
#print axioms GroemerDisks.Branch.small
#print axioms GroemerDisks.Branch.large
#print axioms GroemerDisks.Branch.basic
#print axioms GroemerDisks.Branch.low_price
#print axioms GroemerDisks.Branch.high_price
#print axioms GroemerDisks.Branch.fee_pos
#print axioms GroemerDisks.Branch.growth
#print axioms GroemerDisks.Branch.fees_eq
#print axioms GroemerDisks.Branch.budget137
#print axioms GroemerDisks.Branch.expensive
#print axioms GroemerDisks.Branch.equality
#print axioms GroemerDisks.Branch.Fan137.rigid
#print axioms GroemerDisks.Branch.prices
#print axioms GroemerDisks.Branch.over
#print axioms GroemerDisks.Branch.restoration
#print axioms GroemerDisks.Branch.split
#print axioms GroemerDisks.Branch.short_walk
#print axioms GroemerDisks.Branch.cut_price
#print axioms GroemerDisks.Branch.corner_price
#print axioms GroemerDisks.Branch.at_top
#print axioms GroemerDisks.Branch.at_R
#print axioms GroemerDisks.Branch.interval
