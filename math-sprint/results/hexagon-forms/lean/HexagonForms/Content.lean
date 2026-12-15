module
public import HexagonForms.Lift
public import HexagonForms.Plane

/-! The content of a form is read directly from its target triple. -/
@[expose] public section
namespace HexagonForms
set_option maxHeartbeats 1500000

theorem frame_bezout (p q : Q) (pr : Prim (tail (bar p*q))) :
    ∃ a b : Q, p*a + q*b = sc 1 := by
  have hp : 0 < norm (bar p) := by
    rw [norm_bar]
    by_contra e
    have h := norm_zero (show norm p=0 by have := norm_nonneg p; omega)
    obtain ⟨f,hf⟩ := pr
    rw [h] at hf
    simp [eval,tail,sc,bar] at hf
  obtain ⟨g,hg,⟨x,y,hs⟩,⟨a,ha⟩,⟨b,hb⟩⟩ := gcd_exists (bar p) (bar q) hp
  have h1 : bar p*q = sc (norm g)*(a*bar b) := by
    have hq : q = bar g*bar b := by rw [← barmul,← hb,barb]
    rw [ha,hq,← assoc,assoc a,norm_right,cent,assoc]
  obtain ⟨f,hf⟩ := pr
  rw [h1,scale_eval] at hf
  have dvd : norm g ∣ 1 := ⟨_,hf.symm⟩
  have one : norm g=1 := by have := Int.le_of_dvd (by decide : (0:ℤ)<1) dvd; omega
  have ba (u v : Q) : bar (u+v) = bar u + bar v := by ext <;> dsimp [bar] <;> ring
  have eh : bar g = p*bar x + q*bar y := by
    exact (congrArg bar hs).trans (by rw [ba,barmul,barmul,barb,barb])
  refine ⟨bar x*g,bar y*g,?_⟩
  rw [← assoc,← assoc q,← qadd,← eh,norm_left,one]

theorem action_first (p q : Q) : q*bar p*p = sc (norm p)*q := by
  rw [assoc,norm_left,cent]

theorem action_second (p q : Q) :
    q*bar p*q = sc (tr (bar p*q))*q - sc (norm q)*p := by
  have e : bar p*q = sc (tr (bar p*q)) - bar q*p := by
    ext <;> dsimp [bar,tr,sc] <;> ring
  calc
    _ = q*(bar p*q) := assoc _ _ _
    _ = q*(sc (tr (bar p*q)) - bar q*p) := congrArg (q*·) e
    _ = _ := by rw [subleft,cent,← assoc,norm_right]

theorem content_to_target (p q : Q) (pr : Prim (right (wedge p q))) (n : ℤ)
    (ha : n ∣ norm p) (hb : n ∣ tr (bar p*q)) (hc : n ∣ norm q) :
    Divides n (left (wedge p q)) := by
  rw [right_id] at pr
  obtain ⟨u,v,e⟩ := frame_bezout p q pr
  obtain ⟨a,h1⟩ := ha
  obtain ⟨b,h2⟩ := hb
  obtain ⟨c,h3⟩ := hc
  have eq : q*bar p = sc n*(sc a*q*u + (sc b*q-sc c*p)*v) := by
    have h : q*bar p = q*bar p*sc 1 := by
      generalize q*bar p = z
      ext <;> simp [sc]
    calc
      _ = q*bar p*sc 1 := h
      _ = _ := by
        rw [← e,dist,← assoc _ p,← assoc _ q v, action_first,action_second,h1,h2,h3,
          ← scalar_mul,← scalar_mul,← scalar_mul]
        rw [dist (sc n),← assoc (sc n) _ u,← assoc (sc n) _ v,subleft,
          ← assoc (sc n) (sc a),← assoc (sc n) (sc b),← assoc (sc n) (sc c)]
  rw [left_id,eq]
  generalize sc a * q * u + (sc b * q - sc c * p) * v = z
  exact ⟨⟨z.y,by simp [tail,sc]⟩,⟨z.u,by simp [tail,sc]⟩,⟨z.v,by simp [tail,sc]⟩⟩

theorem coeff_div {p q z : Q} {a b n : ℤ} (pr : Prim (right (wedge p q)))
    (h : lin p q a b = sc n*z) : n ∣ a ∧ n ∣ b := by
  obtain ⟨f,hf⟩ := pr
  change coeff f p q = 1 at hf
  have e : coeff f (lin p q a b) q = a*coeff f p q := by
    rw [lin_scale]; dsimp [coeff,wedge,right,eval]; ring
  have j : coeff f p (lin p q a b) = b*coeff f p q := by
    rw [lin_scale]; dsimp [coeff,wedge,right,eval]; ring
  rw [h,hf,mul_one] at e j
  refine ⟨⟨coeff f z q,?_⟩,⟨coeff f p z,?_⟩⟩
  · rw [← e]; dsimp [coeff,wedge,right,eval,sc]; ring
  · rw [← j]; dsimp [coeff,wedge,right,eval,sc]; ring

theorem content (p q : Q) (pr : Prim (right (wedge p q))) (n : ℤ) :
    Divides n (left (wedge p q)) ↔ n ∣ norm p ∧ n ∣ tr (bar p*q) ∧ n ∣ norm q := by
  refine ⟨?_,fun h => content_to_target p q pr n h.1 h.2.1 h.2.2⟩
  rw [left_id]
  intro h
  have split (x : Q) (k : Divides n (tail x)) : ∃ e z, x = sc e + sc n*z := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := k
    refine ⟨x.x,⟨0,a,b,c⟩,?_⟩
    dsimp [tail] at ha hb hc
    ext <;> simp [sc,ha,hb,hc]
  obtain ⟨e,z,he⟩ := split _ h
  have first : lin p q (-e) (norm p) = sc n*(z*p) := by
    have h1 := action_first p q
    rw [he,qadd,assoc (sc n)] at h1
    unfold lin
    rw [← h1]
    generalize sc n*(z*p) = x
    ext <;> dsimp [sc] <;> ring
  have second : lin p q (-norm q) (tr (bar p*q)-e) = sc n*(z*q) := by
    have h2 := action_second p q
    rw [he,qadd,assoc (sc n)] at h2
    have j (u v w t : Q) (a : u + v = w-t) : v = w-t-u := by
      rw [← a]
      ext <;> dsimp <;> ring
    rw [j _ _ _ _ h2]
    unfold lin
    generalize tr (bar p*q) = b
    generalize norm q = c
    ext <;> dsimp [sc] <;> ring
  obtain ⟨a,b⟩ := coeff_div pr first
  obtain ⟨c,d⟩ := coeff_div pr second
  exact ⟨b,by simpa using dvd_sub d a,by simpa using c⟩

end HexagonForms
