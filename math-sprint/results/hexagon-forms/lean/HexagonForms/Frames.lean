module
public import HexagonForms.Division

/-! Existence and uniqueness up to one common left unit for the frame
with prescribed first norm and prescribed right product. -/
@[expose] public section
namespace HexagonForms

set_option maxHeartbeats 1200000

theorem normal_divisor {A C : ℤ} {m g : Q} (hm : norm m = A*C)
    (h : Span (sc A) (bar m) g) : A ∣ norm g := by
  obtain ⟨a,b,rfl⟩ := h
  rw [cent, norm_add, norm_mul, norm_sc, norm_mul, norm_bar, hm, barmul]
  have hb : bar (sc A) = sc A := by ext <;> simp [bar,sc]
  rw [hb,cent,assoc]
  generalize bar a * (b*bar m) = y
  have ht : tr (sc A * y) = A * tr y := by dsimp [tr,sc]; ring
  rw [ht]
  exact ⟨A*norm a + tr y + norm b*C, by ring⟩

theorem reverse_divisor {A : ℤ} {m g a r : Q} (prim : Prim (tail m))
    (ha : sc A = a*g) (hr : m = bar g*r) : norm g ∣ A := by
  obtain ⟨v,hv⟩ := prim
  have h : sc A * m = sc (norm g) * (a*r) := by
    rw [ha,hr,← assoc,assoc a,norm_right,cent,assoc]
  have he := congrArg (fun q => eval v (tail q)) h
  simp only [scale_eval,hv,mul_one] at he
  exact ⟨_,he⟩

theorem make_frame {A C : ℤ} {m : Q}
    (ha : 0 < A) (hm : norm m = A*C) (prim : Prim (tail m)) :
    ∃ p q : Q, norm p = A ∧ norm q = C ∧ bar p*q = m ∧ Span (sc A) (bar m) p := by
  have hp : 0 < norm (sc A) := by rw [norm_sc]; exact sq_pos_of_pos ha
  obtain ⟨g,hg,h,a,⟨b,hb⟩⟩ := gcd_exists _ (bar m) hp
  obtain ⟨u,hu⟩ := a
  have hr : m = bar g * bar b := by rw [← barmul, ← hb,barb]
  have eq := Int.dvd_antisymm ha.le hg.le (normal_divisor hm h) (reverse_divisor prim hu hr)
  have hc := hm
  rw [hr, norm_mul, norm_bar g, ← eq] at hc
  exact ⟨g,bar b,eq.symm,mul_left_cancel₀ ha.ne' hc,hr.symm,h⟩

theorem left_unit (u p q : Q) (hu : norm u = 1) :
    bar (u*p)*(u*q) = bar p*q := by
  rw [barmul, ← assoc,assoc (bar p),norm_left,hu]
  have h : bar p * sc 1 = bar p := by ext <;> simp [sc]
  rw [h]

theorem of_span {m g h p q : Q}
    (hg : 0 < norm g) (hs : Span (sc (norm g)) (bar m) g)
    (hh : bar g*h = m) (hp : norm p = norm g) (hq : bar p*q = m) :
    ∃ u : Q, norm u = 1 ∧ g = u*p ∧ h = u*q := by
  obtain ⟨a,b,he⟩ := hs
  let u := a*bar p + b*bar q
  have eg : g = u*p := by
    unfold u
    rw [qadd,assoc,assoc b,norm_left,hp,← qbar]
    exact he
  have hu : norm u = 1 := by
    apply mul_right_cancel₀ hg.ne'
    simpa only [norm_mul,hp,one_mul] using (congrArg norm eg).symm
  refine ⟨u,hu,eg,?_⟩
  have heq : bar g*h = bar g*(u*q) := by
    rw [hh,eg,left_unit _ _ _ hu,hq]
  have f := congrArg (fun x => g*x) heq
  simp only [← assoc g (bar g),norm_right] at f
  generalize u*q = z at f ⊢
  ext
  all_goals
    apply mul_left_cancel₀ hg.ne'
  · simpa [sc] using congrArg Q.x f
  · simpa [sc] using congrArg Q.y f
  · simpa [sc] using congrArg Q.u f
  · simpa [sc] using congrArg Q.v f
where
  qbar : bar m = bar q * p := by rw [← hq,barmul,barb]

theorem frame_unique {p q r s : Q} (hp : 0 < norm p) (pr : Prim (tail (bar p*q)))
    (h : norm p = norm r) (e : bar p*q = bar r*s) :
    ∃ u : Q, norm u = 1 ∧ r = u*p ∧ s = u*q := by
  have nm : norm (bar p*q) = norm p * norm q := by rw [norm_mul,norm_bar]
  obtain ⟨g,k,hg,_,hk,hs⟩ := make_frame hp nm pr
  have hgp : 0 < norm g := hg.symm ▸ hp
  rw [← hg] at hs
  obtain ⟨u,hu,up,uq⟩ := of_span hgp hs hk hg.symm rfl
  obtain ⟨v,hv,vr,vs⟩ := of_span hgp hs hk (h.symm.trans hg.symm) e.symm
  have inv (x : Q) : bar v * (v*x) = x := by
    rw [← assoc, norm_left, hv]
    ext <;> simp [sc]
  exact ⟨bar v*u, by rw [norm_mul,norm_bar,hv,hu,mul_one],
    by rw [assoc,← up,vr,inv], by rw [assoc,← uq,vs,inv]⟩

end HexagonForms
