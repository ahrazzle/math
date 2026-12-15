module
public import HexagonForms.Lift
public import HexagonForms.Content
public import HexagonForms.Mass
public import HexagonForms.Reduced

/-!
Direct correspondence for Kurz II.11 (5). The existence input is just
a representation by Dickson's diagonal ternary form. It need not be primitive.
-/
@[expose] public section
namespace HexagonForms

theorem square_mod_four (x : ℤ) :
    x%2=0 ∧ x^2%4=0 ∨ x%2=1 ∧ x^2%4=1 := by
  generalize h : x/2=m
  by_cases e : x%2=0
  · refine Or.inl ⟨e,?_⟩
    rw [show x = 2*m by omega, show (2*m)^2 = 4*m^2 by ring]
    omega
  · refine Or.inr ⟨by omega,?_⟩
    rw [show x = 2*m+1 by omega, show (2*m+1)^2 = 4*(m^2+m)+1 by ring]
    omega

theorem seed {D : ℤ} (pos : 0 < D) (res : D%4=0 ∨ D%4=3)
    (h9 : ¬9 ∣ D) (diag : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D) :
    ∃ r, Prim r ∧ size r = D := by
  obtain ⟨x,y,z,h⟩ := diag
  have e : x%2=y%2 ∨ x%2=z%2 := by
    have := square_mod_four x
    have := square_mod_four y
    have := square_mod_four z
    omega
  have aux (a b : ℤ) (he : x%2=a%2) (hs : x^2+3*a^2+3*b^2=D) :
      ∃ r, Prim r ∧ size r = D := by
    let u : T := ⟨b,(x-a)/2,a⟩
    have hu : size u = D := by
      have hk : x = 2*((x-a)/2)+a := by omega
      dsimp [u,size]
      linear_combination hs - (x+2*((x-a)/2)+a)*hk
    rw [← hu] at pos h9 ⊢
    exact primitive_seed _ pos h9
  rcases e with e|e
  · exact aux y z e h
  · exact aux z y e (by linarith)

/-- The bijection itself, expressed without an orbit quotient. -/
theorem bijection {D : ℤ} {I : Type} {F : I → Form}
    (pos : 0 < D) (res : D%4=0 ∨ D%4=3) (h9 : ¬9 ∣ D)
    (diag : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D) (rep : Representatives D F) :
    ∃ r, Prim r ∧ size r = D ∧
      Function.Bijective (forget (r := r) (F := F)) ∧
      ∀ i, Nat.card (Targets r (F i)) * Nat.card (Aut (F i)) = 12 := by
  obtain ⟨r,hp,rfl⟩ := seed pos res h9 diag
  exact ⟨r,hp,rfl,class_bijection hp rep,fun i => mass hp pos (rep.good i)⟩

/-- The counting identity for any complete finite system of proper
representatives, with the Hurwitz weight defined by proper automorphisms. -/
theorem identity {D : ℤ} {I : Type} [Fintype I] {F : I → Form}
    (pos : 0 < D) (res : D%4=0 ∨ D%4=3) (h9 : ¬9 ∣ D)
    (diag : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D) (rep : Representatives D F) :
    weight D * (Nat.card (All D) : ℚ) = 6 * hurwitz F := by
  obtain ⟨r,hp,rfl⟩ := seed pos res h9 diag
  exact weighted_identity hp pos rep

/-- The bijection for the explicit finite list of Gauss reduced forms. -/
theorem bijection_reduced {D : ℤ} (pos : 0 < D) (res : D%4=0 ∨ D%4=3) (h9 : ¬9 ∣ D)
    (diag : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D) :
    ∃ r, Prim r ∧ size r = D ∧
      Function.Bijective (forget (r := r) (F := (Subtype.val : ReducedForm D → Form))) ∧
      ∀ i : ReducedForm D, Nat.card (Targets r i.val) * Nat.card (Aut i.val) = 12 :=
  bijection pos res h9 diag (reduced_representatives pos)

/-- The counting identity summed over the Gauss reduced forms of discriminant −D. -/
theorem identity_reduced {D : ℤ} (pos : 0 < D) (res : D%4=0 ∨ D%4=3) (h9 : ¬9 ∣ D)
    (diag : ∃ x y z : ℤ, x^2+3*y^2+3*z^2=D) :
    weight D * (Nat.card (All D) : ℚ) = 6 * hurwitz (Subtype.val : ReducedForm D → Form) :=
  identity pos res h9 diag (reduced_representatives pos)

end HexagonForms
