module
import HexagonForms

open HexagonForms

-- Restate the weighted identity without the wrappers for either count.
private theorem expanded_identity {D : ℤ} {I : Type} [Fintype I] {F : I → Form}
    (pos : 0 < D) (res : D%4=0 ∨ D%4=3) (h9 : ¬9 ∣ D)
    (h : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D)
    (good : ∀ i, 0 < (F i).A ∧ 4*(F i).A*(F i).C-(F i).B^2 = D)
    (cover : ∀ g, valid D g → ∃ i, Proper g (F i))
    (unique : ∀ i j, Proper (F i) (F j) → i=j) :
    (if 3 ∣ D then (1 : ℚ) else 1/2) *
      Nat.card {s : T // 3*s.t^2 + 4*(s.a^2+s.a*s.b+s.b^2) = D} =
    6 * ∑ i, (2 : ℚ) / Nat.card {m : HexagonForms.Matrix //
      m.a*m.d-m.b*m.c=1 ∧ change (F i) m.a m.b m.c m.d = F i} :=
  HexagonForms.identity (F := F) pos res h9 h ⟨good,cover,unique⟩

-- The same identity over the Gauss reduced forms, with no representative hypothesis.
private theorem expanded_identity_reduced {D : ℤ}
    (pos : 0 < D) (res : D%4=0 ∨ D%4=3) (h9 : ¬9 ∣ D)
    (h : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D) :
    (if 3 ∣ D then (1 : ℚ) else 1/2) *
      Nat.card {s : T // 3*s.t^2 + 4*(s.a^2+s.a*s.b+s.b^2) = D} =
    6 * ∑ f : {f : Form // Reduced D f}, (2 : ℚ) / Nat.card {m : HexagonForms.Matrix //
      m.a*m.d-m.b*m.c=1 ∧ change f.val m.a m.b m.c m.d = f.val} :=
  HexagonForms.identity_reduced pos res h9 h

-- Reduced D f unfolds to Gauss's inequalities for a positive form of discriminant −D.
example (D : ℤ) (f : Form) : Reduced D f ↔ (0 < f.A ∧ 4*f.A*f.C-f.B^2 = D) ∧
    -f.A < f.B ∧ f.B ≤ f.A ∧ f.A ≤ f.C ∧ (f.A = f.C → 0 ≤ f.B) := Iff.rfl

#print axioms HexagonForms.division
#print axioms HexagonForms.gcd_exists
#print axioms HexagonForms.make_frame
#print axioms HexagonForms.frame_unique
#print axioms HexagonForms.wedge_exists
#print axioms HexagonForms.pair_exists
#print axioms HexagonForms.coordinates
#print axioms HexagonForms.form_exists
#print axioms HexagonForms.same_orbit_iff
#print axioms HexagonForms.frame_card
#print axioms HexagonForms.fiber_card
#print axioms HexagonForms.mass
#print axioms HexagonForms.class_bijection
#print axioms HexagonForms.side_weight
#print axioms HexagonForms.weighted_identity
#print axioms HexagonForms.good_trial
#print axioms HexagonForms.lift_prime
#print axioms HexagonForms.content
#print axioms HexagonForms.primitive_seed
#print axioms HexagonForms.seed
#print axioms HexagonForms.bijection
#print axioms HexagonForms.identity
#print axioms expanded_identity
#print axioms HexagonForms.reduced_representatives
#print axioms HexagonForms.no_diag_mod_three
#print axioms HexagonForms.diag_nine_descent
#print axioms HexagonForms.bijection_reduced
#print axioms HexagonForms.identity_reduced
#print axioms expanded_identity_reduced
