module
public import HexagonForms.Mass
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Ring.Abs

/-! Gauss reduction. The reduced forms of a positive discriminant −D form an explicit
finite complete system of proper representatives, and two sharp local obstructions
for Dickson's diagonal form are recorded. -/
@[expose] public section
namespace HexagonForms

set_option maxHeartbeats 1200000

/-- Gauss reduced positive forms: |B| ≤ A ≤ C, with B ≥ 0 when |B| = A or A = C. -/
def Reduced (D : ℤ) (f : Form) : Prop :=
  valid D f ∧ -f.A < f.B ∧ f.B ≤ f.A ∧ f.A ≤ f.C ∧ (f.A = f.C → 0 ≤ f.B)

instance (D : ℤ) : DecidablePred (Reduced D) := fun f =>
  inferInstanceAs (Decidable ((0 < f.A ∧ 4*f.A*f.C - f.B^2 = D) ∧ -f.A < f.B ∧
    f.B ≤ f.A ∧ f.A ≤ f.C ∧ (f.A = f.C → 0 ≤ f.B)))

abbrev ReducedForm (D : ℤ) := { f : Form // Reduced D f }

/-! Proper equivalence is an equivalence relation. -/

theorem change_comp (f : Form) (a b c d a' b' c' d' : ℤ) :
    change (change f a b c d) a' b' c' d' =
      change f (a*a'+c*b') (b*a'+d*b') (a*c'+c*d') (b*c'+d*d') := by
  ext <;> simp only [change, quad] <;> ring

theorem change_id (f : Form) : change f 1 0 0 1 = f := by
  ext <;> simp only [change, quad] <;> ring

theorem change_inv (f : Form) {a b c d : ℤ} (h : a*d-b*c=1) :
    change (change f a b c d) d (-b) (-c) a = f := by
  rw [change_comp, show a*d+c*(-b) = 1 by linarith, show b*d+d*(-b) = 0 by ring,
    show a*(-c)+c*a = 0 by ring, show b*(-c)+d*a = 1 by linarith, change_id]

theorem disc_change (f : Form) (a b c d : ℤ) :
    disc (change f a b c d) = (a*d-b*c)^2 * disc f := by
  simp only [disc, change, quad]
  ring

theorem proper_refl (f : Form) : Proper f f := ⟨1,0,0,1,by norm_num,change_id f⟩

theorem proper_symm {f g : Form} (h : Proper f g) : Proper g f := by
  obtain ⟨a,b,c,d,hd,rfl⟩ := h
  exact ⟨d,-b,-c,a,by linarith,change_inv f hd⟩

theorem proper_trans {f g h : Form} (p : Proper f g) (q : Proper g h) : Proper f h := by
  obtain ⟨a,b,c,d,hd,rfl⟩ := p
  obtain ⟨a',b',c',d',hd',rfl⟩ := q
  refine ⟨_,_,_,_,?_,(change_comp f a b c d a' b' c' d').symm⟩
  calc (a*a'+c*b')*(b*c'+d*d') - (b*a'+d*b')*(a*c'+c*d')
      = (a*d-b*c)*(a'*d'-b'*c') := by ring
    _ = 1 := by rw [hd,hd']; norm_num

theorem valid_pos_C {D : ℤ} {f : Form} (pos : 0 < D) (h : valid D f) : 0 < f.C := by
  obtain ⟨hA,hd⟩ := h
  unfold disc at hd
  refine not_le.1 fun hc => ?_
  nlinarith [sq_nonneg f.B, mul_nonpos_of_nonneg_of_nonpos hA.le hc]

/-! Finiteness: a reduced form lies in an explicit box. -/

theorem reduced_bounds {D : ℤ} {f : Form} (h : Reduced D f) :
    1 ≤ f.A ∧ f.A ≤ D ∧ -D ≤ f.B ∧ f.B ≤ D ∧ 1 ≤ f.C ∧ f.C ≤ D := by
  obtain ⟨⟨hA,hd⟩,h1,h2,h3,_⟩ := h
  unfold disc at hd
  have hB : f.B^2 ≤ f.A^2 := by nlinarith
  have hAC : f.A*f.A ≤ f.A*f.C := mul_le_mul_of_nonneg_left h3 hA.le
  have k : 3*f.A^2 ≤ D := by nlinarith
  have kA : f.A ≤ D := by nlinarith
  have kC : f.C ≤ D := by
    have : 0 ≤ f.C*(f.A-1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨by omega,kA,by omega,by omega,by omega,kC⟩

/-- All candidate forms with 1 ≤ A ≤ D, −D ≤ B ≤ D and 1 ≤ C ≤ D. -/
def box (D : ℤ) : Finset Form :=
  ((Finset.Icc 1 D ×ˢ Finset.Icc (-D) D) ×ˢ Finset.Icc 1 D).image
    (fun p => ⟨p.1.1,p.1.2,p.2⟩)

theorem mem_reduced_list (D : ℤ) (f : Form) :
    f ∈ (box D).filter (Reduced D) ↔ Reduced D f := by
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨a1,a2,b1,b2,c1,c2⟩ := reduced_bounds h
  exact Finset.mem_image.2 ⟨((f.A,f.B),f.C),Finset.mem_product.2
    ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨a1,a2⟩,Finset.mem_Icc.2 ⟨b1,b2⟩⟩,
      Finset.mem_Icc.2 ⟨c1,c2⟩⟩,rfl⟩

instance (D : ℤ) : Fintype (ReducedForm D) :=
  Fintype.subtype ((box D).filter (Reduced D)) (mem_reduced_list D)

theorem reduced_empty {D : ℤ} (h : D ≤ 0) : IsEmpty (ReducedForm D) := by
  refine ⟨fun f => ?_⟩
  have := reduced_bounds f.property
  omega

/-! Existence: every positive form reduces. -/

theorem reduce_exists {D : ℤ} (pos : 0 < D) (n : ℕ) :
    ∀ f : Form, valid D f → f.A.toNat = n → ∃ g, Reduced D g ∧ Proper f g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf hn
  obtain ⟨hA,hd⟩ := hf
  have h2A : 0 < 2*f.A := by linarith
  have hdiv := Int.mul_ediv_add_emod (f.A-f.B) (2*f.A)
  have hr0 := Int.emod_nonneg (f.A-f.B) h2A.ne'
  have hr1 := Int.emod_lt_of_pos (f.A-f.B) h2A
  generalize (f.A-f.B)/(2*f.A) = q at hdiv
  generalize (f.A-f.B)%(2*f.A) = r at hdiv hr0 hr1
  -- Shift B into (−A, A] without changing A.
  have p1 : Proper f (change f 1 0 q 1) := ⟨1,0,q,1,by ring,rfl⟩
  generalize e1 : change f 1 0 q 1 = f1 at p1
  have e1A : f1.A = f.A := by rw [← e1]; simp only [change, quad]; ring
  have e1B : f1.B = f.A - r := by rw [← e1]; simp only [change, quad]; linarith
  have hv1 : valid D f1 := ⟨by rw [e1A]; exact hA,by rw [← e1,disc_change,hd]; ring⟩
  have hC1 := valid_pos_C pos hv1
  -- The swap (A, B, C) ↦ (C, −B, A).
  have p2 : Proper f1 (change f1 0 (-1) 1 0) := ⟨0,-1,1,0,by norm_num,rfl⟩
  generalize e2 : change f1 0 (-1) 1 0 = f2 at p2
  have e2A : f2.A = f1.C := by rw [← e2]; simp only [change, quad]; ring
  have e2B : f2.B = -f1.B := by rw [← e2]; simp only [change, quad]; ring
  have e2C : f2.C = f1.A := by rw [← e2]; simp only [change, quad]; ring
  have hv2 : valid D f2 := ⟨by rw [e2A]; exact hC1,by rw [← e2,disc_change,hv1.2]; ring⟩
  rcases lt_trichotomy f1.A f1.C with hlt|heq|hgt
  · exact ⟨f1,⟨hv1,by omega,by omega,hlt.le,fun h => absurd h hlt.ne⟩,p1⟩
  · by_cases hB : 0 ≤ f1.B
    · exact ⟨f1,⟨hv1,by omega,by omega,heq.le,fun _ => hB⟩,p1⟩
    · exact ⟨f2,⟨hv2,by omega,by omega,by omega,fun _ => by omega⟩,proper_trans p1 p2⟩
  · obtain ⟨g,hg,p3⟩ := ih f2.A.toNat (by omega) f2 hv2 rfl
    exact ⟨g,hg,proper_trans p1 (proper_trans p2 p3)⟩

/-! Uniqueness: distinct reduced forms are properly inequivalent. -/

theorem quad_lower {f : Form} (h1 : -f.A < f.B) (h2 : f.B ≤ f.A) (x y : ℤ) :
    f.A * |x|^2 - f.A * |x| * |y| + f.C*|y|^2 ≤ quad f x y := by
  have hB : |f.B| ≤ f.A := abs_le.2 ⟨by linarith,h2⟩
  have e : |f.B*x*y| = |f.B| * |x| * |y| := by rw [abs_mul,abs_mul]
  have l : -|f.B*x*y| ≤ f.B*x*y := neg_abs_le _
  have m : |f.B| * |x| * |y| ≤ f.A * |x| * |y| := by
    have := mul_nonneg (abs_nonneg x) (abs_nonneg y)
    nlinarith
  unfold quad
  rw [sq_abs,sq_abs]
  linarith

theorem quad_ge_C {D : ℤ} {f : Form} (h : Reduced D f) (x : ℤ) {y : ℤ} (hy : y ≠ 0) :
    f.C ≤ quad f x y := by
  obtain ⟨⟨hA,_⟩,h1,h2,h3,_⟩ := h
  have q := quad_lower h1 h2 x y
  have hv : 1 ≤ |y| := Int.one_le_abs hy
  have hv2 : 1 ≤ |y|^2 := by nlinarith
  have hC : f.C ≤ f.C*|y|^2 := by nlinarith
  by_cases hx : x = 0
  · subst hx
    simp only [abs_zero] at q
    linarith
  · have hu : 1 ≤ |x| := Int.one_le_abs hx
    have huv : 1 ≤ |x| * |y| := by nlinarith
    have k1 : f.A ≤ f.A*(|x| * |y|) := by nlinarith
    have k2 : f.C - f.A ≤ (f.C-f.A)*|y|^2 := by nlinarith
    nlinarith [sq_nonneg (|x|-|y|), mul_nonneg hA.le (sq_nonneg (|x|-|y|))]

theorem reduced_unique {D : ℤ} {f g : Form} (hf : Reduced D f) (hg : Reduced D g)
    (p : Proper f g) : f = g := by
  obtain ⟨a,b,c,d,hdet,e⟩ := p
  have gA : quad f a b = g.A := congrArg Form.A e
  have gB : 2*f.A*a*c + f.B*(a*d+b*c) + 2*f.C*b*d = g.B := congrArg Form.B e
  have e' : change g d (-b) (-c) a = f := by rw [← e]; exact change_inv f hdet
  have fA : quad g d (-b) = f.A := congrArg Form.A e'
  obtain ⟨⟨fA0,fD⟩,f1,f2,f3,f4⟩ := hf
  obtain ⟨⟨gA0,gD⟩,g1,g2,g3,g4⟩ := hg
  by_cases hb : b = 0
  · subst hb
    have had : a*d = 1 := by linarith
    have ha : a = 1 ∨ a = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]
    have ha2 : a^2 = 1 := by rcases ha with rfl|rfl <;> norm_num
    have hA : g.A = f.A := by
      rw [← gA]
      simp only [quad]
      linear_combination f.A*ha2
    have hB : g.B - f.B = 2*f.A*(a*c) := by
      rw [← gB, show a*d+0*c = 1 by linarith]
      ring
    have t1 : a*c < 1 := by
      refine not_le.1 fun k => ?_
      nlinarith [mul_le_mul_of_nonneg_left k fA0.le]
    have t2 : -1 < a*c := by
      refine not_le.1 fun k => ?_
      nlinarith [mul_le_mul_of_nonneg_left k fA0.le]
    have t : a*c = 0 := by omega
    have hc : c = 0 := by
      rcases mul_eq_zero.1 t with h|h
      · rcases ha with h'|h' <;> omega
      · exact h
    subst hc
    subst e
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      ext <;> simp only [change, quad] <;> ring
  · have k1 := quad_ge_C ⟨⟨fA0,fD⟩,f1,f2,f3,f4⟩ a hb
    have k2 := quad_ge_C ⟨⟨gA0,gD⟩,g1,g2,g3,g4⟩ d (neg_ne_zero.2 hb)
    have hA : f.A = g.A := by linarith
    have hf' : f.A = f.C := by linarith
    have hg' : g.A = g.C := by linarith
    have b1 := f4 hf'
    have b2 := g4 hg'
    unfold disc at fD gD
    have sq : (f.B-g.B)*(f.B+g.B) = 0 := by
      rw [← hf',← hg',← hA] at *
      nlinarith
    have hB : f.B = g.B := by
      rcases mul_eq_zero.1 sq with k|k <;> linarith
    exact Form.ext hA hB (by linarith)

theorem reduced_representatives {D : ℤ} (pos : 0 < D) :
    Representatives D (Subtype.val : ReducedForm D → Form) where
  good i := i.property.1
  cover g hg := by
    obtain ⟨f,hf,p⟩ := reduce_exists pos _ g hg rfl
    exact ⟨⟨f,hf⟩,p⟩
  unique i j p := Subtype.ext (reduced_unique i.property j.property p)

/-! Local obstructions for Dickson's diagonal form x² + 3y² + 3z². -/

theorem square_mod_three (x : ℤ) :
    x%3=0 ∧ x^2%9=0 ∨ x%3≠0 ∧ x^2%3=1 := by
  generalize h : x/3=m
  have e : x = 3*m ∨ x = 3*m+1 ∨ x = 3*m+2 := by omega
  rcases e with e|e|e <;> rw [e]
  · refine Or.inl ⟨by omega,?_⟩
    rw [show (3*m)^2 = 9*m^2 by ring]
    omega
  · refine Or.inr ⟨by omega,?_⟩
    rw [show (3*m+1)^2 = 3*(3*m^2+2*m)+1 by ring]
    omega
  · refine Or.inr ⟨by omega,?_⟩
    rw [show (3*m+2)^2 = 3*(3*m^2+4*m+1)+1 by ring]
    omega

theorem no_diag_mod_three {D : ℤ} (h : D % 3 = 2) :
    ¬ ∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = D := by
  rintro ⟨x,y,z,hs⟩
  rcases square_mod_three x with ⟨_,k⟩|⟨_,k⟩ <;> omega

theorem diag_nine_descent {D : ℤ} (h9 : 9 ∣ D) :
    (∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = D) ↔
      (∃ x y z : ℤ, x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = D / 9) := by
  obtain ⟨k,rfl⟩ := h9
  rw [show 9*k/9 = k by omega]
  constructor
  · rintro ⟨x,y,z,hs⟩
    rcases square_mod_three x with ⟨hx,_⟩|⟨_,kx⟩
    · obtain ⟨a,rfl⟩ : ∃ a, x = 3*a := ⟨x/3,by omega⟩
      have h1 : 3*a^2 + y^2 + z^2 = 3*k := by linarith
      rcases square_mod_three y with ⟨hy,_⟩|⟨_,ky⟩ <;>
        rcases square_mod_three z with ⟨hz,_⟩|⟨_,kz⟩
      · obtain ⟨b,rfl⟩ : ∃ b, y = 3*b := ⟨y/3,by omega⟩
        obtain ⟨c,rfl⟩ : ∃ c, z = 3*c := ⟨z/3,by omega⟩
        exact ⟨a,b,c,by linarith⟩
      all_goals omega
    · omega
  · rintro ⟨x,y,z,hs⟩
    exact ⟨3*x,3*y,3*z,by linear_combination 9*hs⟩

end HexagonForms
