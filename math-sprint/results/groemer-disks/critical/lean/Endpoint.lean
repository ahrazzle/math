module
public import GroemerDisks

@[expose] public section
noncomputable section
namespace GroemerDisks.Endpoint
open Real
set_option maxHeartbeats 3000000

def tau : ℝ := π/3
def rate : ℝ := 2.605085
def extra : ℝ := 0.094915

theorem constants : 1.04716 < tau ∧ 1.366 < critical ∧ rate+extra=2.7 ∧
    1 < 1.022*tau ∧ 1 < 0.956*tau ∧ 1.5 < 1.96*tau-0.516 ∧
    3 < 2.7*tau-0.896+1.022*tau := by
  unfold tau critical rate extra
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith [pi_gt_d4,rt3_bounds.1]

/-- Induction through a node at which a positive unit of charge remains.
The two nonnegative counts measure lost steps and extra child components. -/
theorem propagate {m n b r x loss split : ℕ}
    (hr : 1 ≤ r) (hn : n ≤ b+m) (hc : 12*m ≤ cap x)
    (hs : x+6+loss+split ≤ b+r) (ht : cap (b+r-1) < 12*n) :
    loss=0 ∧ split=0 ∧ x+6=b+r ∧ (1 ≤ x → cap (x-1) < 12*m) := by
  have h := tight_peel hr hn hc (by omega) ht
  exact ⟨by omega,by omega,h⟩

/-- Each central radial edge requires a fan triangle in excess of three. -/
theorem fan_count (degrees : List (ℕ × ℕ))
    (h : ∀ v ∈ degrees, v.1+3 ≤ v.2) :
    (degrees.map (fun v => v.1-3)).sum ≤ (degrees.map (fun v => v.2-6)).sum := by
  induction degrees with
  | nil => simp
  | cons f fs ih =>
    have hf := h f List.mem_cons_self
    have hi := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,List.sum_cons]
    omega

/-- The marked endpoint is on the same side of the weighted accounting in
both triangles. Its two deviations add. All transfers on the base cancel. -/
theorem marked_pair {u v A B X Y p q r s W : ℝ}
    (hj : rate*A-extra*Y+p+q-W ≤ u)
    (hi : -rate*B-extra*X-r-s+W ≤ v) :
    rate*(A-B)-extra*(X+Y)+p+q-r-s ≤ u+v := by linarith

theorem marked_star {angles : List ℝ} (hl : angles.length=7) (hs : angles.sum=2*π) :
    (angles.map (fun a => extra*(tau-a))).sum = extra*tau := by
  have aux (l : List ℝ) :
      (l.map (fun a => extra*(tau-a))).sum=extra*(l.length*tau-l.sum) := by
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
                     push_cast
                     ring
  rw [aux,hl,hs]
  unfold tau
  push_cast
  ring

structure FaceCharge where
  surplus : ℝ
  work : ℝ
  give : List ℝ
  take : List ℝ
  penalty : ℝ
  certified : work + give.sum - take.sum - penalty ≤ surplus

theorem sum_faces (l : List FaceCharge) :
    (l.map FaceCharge.work).sum + (l.flatMap FaceCharge.give).sum -
    (l.flatMap FaceCharge.take).sum - (l.map FaceCharge.penalty).sum ≤
    (l.map FaceCharge.surplus).sum := by
  induction l with
  | nil => simp
  | cons f l ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.sum_append]
    linarith [f.certified]

/-- Prices can be matched by permutation after appending unused credits.
No exterior or internal receipt can be spent twice. -/
structure Match (energy cost allowance : ℝ) where
  faces : List FaceCharge
  exterior : List ℝ
  unused : List ℝ
  balance : ((faces.flatMap FaceCharge.give) ++ exterior).Perm
    ((faces.flatMap FaceCharge.take) ++ unused)
  left : 0 ≤ unused.sum
  work : cost ≤ (faces.map FaceCharge.work).sum
  loss : (faces.map FaceCharge.penalty).sum ≤ allowance
  area : (faces.map FaceCharge.surplus).sum+exterior.sum ≤ energy

theorem cancel {E c d : ℝ} (m : Match E c d) : c-d ≤ E := by
  have h := m.balance.sum_eq
  rw [List.sum_append, List.sum_append] at h
  linarith [m.left,m.work,m.loss,m.area,sum_faces m.faces]

inductive Evidence (E j : ℝ) : Prop where
  | unit (m : Match E (0.956*tau*(j+1)) 0)
  | many (k h : ℝ) (hk : 2 ≤ k) (hh : h ≤ k) (hj : k ≤ j)
      (m : Match E (1.96*tau*k+1.022*tau*(j-k)) (0.516*h))
  | simple (m : Match E (1.96*tau+1.022*tau*(j-1)) 0)
  | marked (hj : 2 ≤ j)
      (m : Match E ((rate+extra)*tau+1.022*tau*(j-1)) (2*0.448))

theorem exceeds {E j : ℝ} (hj : 1 ≤ j) (hp : Evidence E j) : j+1 < E := by
  obtain ⟨ha,_,hc,hd,he,hf,hg⟩ := constants
  cases hp with
  | unit m =>
    have ho := mul_lt_mul_of_pos_right he (show 0 < j+1 by linarith)
    linarith [cancel m]
  | many k h hk hh hjk m =>
    have ho := mul_lt_mul_of_pos_right hf (show 0 < k by linarith)
    have ht := mul_le_mul_of_nonneg_right hd.le (sub_nonneg.mpr hjk)
    linarith [cancel m]
  | simple m =>
    have ht := mul_le_mul_of_nonneg_right hd.le (sub_nonneg.mpr hj)
    linarith [cancel m]
  | marked h m =>
    have ht := mul_le_mul_of_nonneg_right hd.le (sub_nonneg.mpr h)
    have H := cancel m
    rw [hc] at H
    linarith

variable {n : ℕ} (m : Mesh n)

/-- The geometric input to the comparison. It is needed only for a
shortened walk competitive at the critical parameter. -/
def Input := m.b < threshold n →
    m.A+critical*m.P ≤ target n (bestSteps n) critical →
    Evidence (m.retained critical) ((threshold n:ℝ)-m.b)

theorem short (hx : Exceptional n (threshold n)) (hp : Input m)
    (hb : m.b < threshold n) :
    target n (bestSteps n) critical < m.A+critical*m.P := by
  by_contra! he
  have hj : (m.b:ℝ)+1 ≤ threshold n := by exact_mod_cast hb
  have hh := exceeds (by linarith : (1:ℝ) ≤ (threshold n:ℝ)-m.b) (hp hb he)
  have hs : bestSteps n=threshold n+1 := by rw [bestSteps,ite_eq_left hx]
  have ht := m.cuts.positive crit_range.1.le (show critical ≤ 1.41 by linarith [crit_range.2])
  rw [m.split_cost,hs] at he
  unfold target at he
  unfold Mesh.retained at hh
  unfold critical at *
  push_cast at he
  linarith [ht.1]

def Corner := m.b=threshold n ∧ m.retained critical=0 ∧
    ∃ f, m.removed=[f] ∧ f.x=2*π/3 ∧ f.b=2 ∧ f.c=2

theorem endpoint (hn : 2 ≤ n) (hx : Exceptional n (threshold n))
    (hp : Input m) (hf : m.HasFan) :
    target n (bestSteps n) critical ≤ m.A+critical*m.P ∧
    (m.A+critical*m.P=target n (bestSteps n) critical →
     m.Sharp (bestSteps n) ∨ Corner m) := by
  rcases lt_trichotomy m.b (threshold n) with hb|hb|hb
  · have h := short m hx hp hb
    exact ⟨h.le,fun he => False.elim (h.ne' he)⟩
  · have h := m.missing_step hx hb hf
    exact ⟨h.1, fun he => Or.inr ⟨hb,h.2 he⟩⟩
  have hs : bestSteps n=threshold n+1 := by rw [bestSteps,ite_eq_left hx]
  have hb' : (bestSteps n:ℝ) ≤ m.b := by exact_mod_cast (show bestSteps n ≤ m.b by omega)
  have ht := m.cuts.positive crit_range.1.le (show critical ≤ 1.41 by linarith [crit_range.2])
  have hr := m.retained_nonneg crit_range.1.le
  have hw : m.A+critical*m.P = target n (bestSteps n) critical +
      ((m.b:ℝ)-bestSteps n) + m.retained critical+trimPay critical m.removed := by
    rw [m.split_cost]
    unfold target Mesh.retained critical
    ring
  refine ⟨by linarith [hr.1,hr.2,ht.1],fun he => Or.inl ?_⟩
  have heq : (m.b:ℝ)=bestSteps n := by linarith [hr.1,hr.2,ht.1]
  have hv := ht.2 (by linarith [hr.1,hr.2])
  have hz : trimPay 1 m.removed=0 := by simp [hv,trimPay,areaSum,stretchSum]
  have hw' := m.split_cost 1
  rw [show m.b=bestSteps n by exact_mod_cast heq,hz] at hw'
  apply (certificate_theorem hn m).2.mp
  have h0 : m.retained 1=0 := by linarith [hr.1,hr.2,ht.1]
  unfold Mesh.retained at h0
  unfold candidate alpha
  unfold target at hw'
  linarith

theorem cut_cost {f : Face} (ha : f.x=2*π/3) (hb : f.b=2) (hc : f.c=2) :
    trimPay critical [f]=1 := by
  have hx : f.x=π-π/3 := by rw [ha];ring
  have h := f.coslaw
  rw [hb,hc,hx,cos_pi_sub,cos_pi_div_three] at h
  have hl : f.a=2*√3 := by nlinarith [f.a2,rt3_bounds.1,rt3_sq]
  simp only [trimPay,areaSum,stretchSum,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Face.area,Face.stretch,hx,hb,hc,hl,sin_pi_sub,sin_pi_div_three,critical]
  linarith [rt3_sq]

theorem exact_at_endpoint (hn : 2 ≤ n) (hx : Exceptional n (threshold n))
    (hp : Input m) (hf : m.HasFan) :
    target n (bestSteps n) critical ≤ m.A+critical*m.P ∧
    (m.A+critical*m.P=target n (bestSteps n) critical ↔
      m.Sharp (bestSteps n) ∨ Corner m) := by
  obtain ⟨hl,he⟩ := endpoint m hn hx hp hf
  refine ⟨hl,he,?_⟩
  rintro (hs|⟨hb,hr,f,hf',ha,hb',hc⟩)
  · have ht := (certificate_theorem hn m).2.mpr hs
    unfold candidate alpha at ht
    unfold target
    linarith [congrArg (fun t => (critical-1)*t) hs.2.2.1]
  · have hk : bestSteps n=m.b+1 := by rw [bestSteps,ite_eq_left hx,hb]
    rw [m.split_cost,hf',cut_cost ha hb' hc,hk]
    unfold Mesh.retained at hr
    unfold target critical at *
    push_cast
    linarith

theorem below (hn : 2 ≤ n) (hx : Exceptional n (threshold n))
    (hp : Input m) (hf : m.HasFan) {ρ : ℝ} (hl : 1 ≤ ρ) (hu : ρ < critical) :
    target n (bestSteps n) ρ ≤ m.A+ρ*m.P ∧
    (m.A+ρ*m.P=target n (bestSteps n) ρ ↔ m.Sharp (bestSteps n)) := by
  have h1 := certificate_theorem hn m
  have hR := (endpoint m hn hx hp hf).1
  have heq (h : m.Sharp (bestSteps n)) : m.A+ρ*m.P=target n (bestSteps n) ρ := by
    have he := h1.2.mpr h
    unfold candidate alpha at he
    unfold target
    linarith [congrArg (fun t => (ρ-1)*t) h.2.2.1]
  by_cases ha : m.Sharp (bestSteps n)
  · exact ⟨(heq ha).ge,fun _ => ha,heq⟩
  have h0 := lt_of_le_of_ne h1.1 (fun h => ha (h1.2.mp h.symm))
  have hi := mul_lt_mul_of_pos_left h0 (sub_pos.mpr hu)
  have hj := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hl)
  have h : target n (bestSteps n) ρ < m.A+ρ*m.P := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr crit_range.1.le)
    unfold candidate alpha at hi
    unfold target at hj ⊢
    linarith only [hi,hj]
  exact ⟨h.le,fun he => False.elim (h.ne' he),heq⟩

end GroemerDisks.Endpoint
end
#print axioms GroemerDisks.Endpoint.constants
#print axioms GroemerDisks.Endpoint.propagate
#print axioms GroemerDisks.Endpoint.fan_count
#print axioms GroemerDisks.Endpoint.marked_pair
#print axioms GroemerDisks.Endpoint.marked_star
#print axioms GroemerDisks.Endpoint.sum_faces
#print axioms GroemerDisks.Endpoint.cancel
#print axioms GroemerDisks.Endpoint.exceeds
#print axioms GroemerDisks.Endpoint.short
#print axioms GroemerDisks.Endpoint.endpoint
#print axioms GroemerDisks.Endpoint.cut_cost
#print axioms GroemerDisks.Endpoint.exact_at_endpoint
#print axioms GroemerDisks.Endpoint.below
