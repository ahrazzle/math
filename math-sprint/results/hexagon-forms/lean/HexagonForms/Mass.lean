module
public import HexagonForms.Count
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.NormNum

/-! A complete system of representatives can be any finite listing,
including imprimitive forms. No particular reduction convention is needed. -/
@[expose] public section
namespace HexagonForms
set_option maxHeartbeats 1200000

variable {I : Type}

structure Representatives (D : ℤ) (F : I → Form) : Prop where
  good : ∀ i, valid D (F i)
  cover : ∀ g, valid D g → ∃ i, Proper g (F i)
  unique : ∀ i j, Proper (F i) (F j) → i = j

abbrev Side (r : T) := {s : T // Compatible r s}
abbrev All (D : ℤ) := {s : T // size s = D}

def forget {r : T} {F : I → Form} (w : Σ i, Targets r (F i)) : Side r :=
  ⟨w.2.val,by
    obtain ⟨b,hb⟩ := w.2.property
    rw [← hb]
    have h := compatible b.val.1 b.val.2
    rw [b.property.1] at h
    exact h⟩

theorem class_bijection {r : T} {F : I → Form}
    (pr : Prim r) (rep : Representatives (size r) F) :
    Function.Bijective (forget (r := r) (F := F)) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : x.val = y.val := congrArg Subtype.val h
    obtain ⟨u,hu⟩ := x.property
    obtain ⟨v,hv⟩ := y.property
    have hw := inject (u.property.1.trans v.property.1.symm) (hu.trans (he.trans hv.symm))
    obtain ⟨a,b,c,d,det,h1,h2⟩ := coordinates (by rwa [u.property.1]) hw
    have hg := gram u.val.1 u.val.2 a b c d
    rw [h1,h2,v.property.2,u.property.2] at hg
    have ij := rep.unique i j ⟨a,b,c,d,det,hg.symm⟩
    subst j
    rw [show x=y from Subtype.ext he]
  · intro s
    obtain ⟨p,q,e,l⟩ := pair_exists r s.val s.property
    have pos : 0 < size r := by
      have hnorm : 0 ≤ size r := by
        dsimp [size]
        nlinarith only [sq_nonneg r.t,sq_nonneg r.a,sq_nonneg r.b,sq_nonneg (r.a+r.b)]
      by_contra k
      have hzero : size r = 0 := by omega
      unfold size at hzero
      have a := sq_nonneg r.a
      have b := sq_nonneg r.b
      have c := sq_nonneg r.t
      have d := sq_nonneg (r.a+r.b)
      have ha : r.a=0 := by nlinarith
      have hb : r.b=0 := by nlinarith
      have hc : r.t=0 := by nlinarith
      obtain ⟨f,hf⟩ := pr
      simp [eval,ha,hb,hc] at hf
    have valid' := valid_shape (by rwa [e] : 0 < size (right (wedge p q)))
    rw [e] at valid'
    obtain ⟨i,a,b,c,d,det,hg⟩ := rep.cover _ valid'
    have m := change_one p q det
    let z : Frames r (F i) := ⟨(lin p q a b, lin p q c d),congrArg right m |>.trans e,
      (gram p q a b c d).trans hg⟩
    have hz : other z = s.val := (congrArg left m).trans l
    exact ⟨⟨i,⟨s.val,z,hz⟩⟩,rfl⟩

noncomputable def hurwitz [Fintype I] (F : I → Form) : ℚ :=
  ∑ i : I, (2 : ℚ) / Nat.card (Aut (F i))

theorem side_card [Fintype I] {r : T} {F : I → Form} (pr : Prim r) (pos : 0 < size r)
    (rep : Representatives (size r) F) : (Nat.card (Side r) : ℚ) = 6 * hurwitz F := by
  have hfin (i : I) := mass pr pos (rep.good i)
  have : ∀ i, Finite (Targets r (F i)) := by
    intro i
    apply Nat.finite_of_card_ne_zero
    intro h
    have j := hfin i
    rw [h, zero_mul] at j
    contradiction
  rw [← Nat.card_eq_of_bijective _ (class_bijection pr rep),Nat.card_sigma,hurwitz,
    Nat.cast_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have eq : (Nat.card (Targets r (F i)) : ℚ) * Nat.card (Aut (F i)) = 12 := by
    exact_mod_cast hfin i
  have hne : (Nat.card (Aut (F i)) : ℚ) ≠ 0 := by
    intro e
    rw [e,mul_zero] at eq
    contradiction
  rw [← mul_div_assoc,eq_div_iff hne,eq]
  norm_num

theorem norm_mod (s : T) :
    size s % 3 = 0 ∧ 3 ∣ s.a-s.b ∨ size s % 3 = 1 ∧ ¬ 3 ∣ s.a-s.b := by
  have h : size s = (s.a-s.b)^2 + 3*(s.t^2+(s.a+s.b)^2) := by dsimp [size]; ring
  generalize k : (s.a-s.b)/3 = m
  rw [h]
  generalize s.t^2 + (s.a+s.b)^2 = w
  generalize s.a-s.b = q at k ⊢
  have e : q=3*m ∨ q=3*m+1 ∨ q=3*m+2 := by omega
  rcases e with e|e|e
  · rw [e,show (3*m)^2=3*(3*m^2) by ring]; omega
  · rw [e,show (3*m+1)^2=3*(3*m^2+2*m)+1 by ring]; omega
  · rw [e,show (3*m+2)^2=3*(3*m^2+4*m+1)+1 by ring]; omega

def flip (s : T) : T := ⟨s.t,-s.a,-s.b⟩
theorem flip_size (s : T) : size (flip s) = size s := by dsimp [flip,size]; ring

def weight (D : ℤ) : ℚ := if 3 ∣ D then 1 else 1/2

theorem side_weight {r : T} (hf : Finite (Side r)) :
    weight (size r) * (Nat.card (All (size r)) : ℚ) = Nat.card (Side r) := by
  have a := norm_mod r
  unfold weight
  split
  next h =>
    let f : Side r → All (size r) := fun s => ⟨s.val,s.property.1.symm⟩
    have b : Function.Bijective f := by
      constructor
      · exact fun _ _ e => Subtype.ext (congrArg (fun z : All (size r) => z.val) e)
      · rintro ⟨s,e⟩
        have := norm_mod s
        exact ⟨⟨s,e.symm,by omega⟩,rfl⟩
    rw [Nat.card_eq_of_bijective f b,one_mul]
  next h =>
    let f : Side r ⊕ Side r → All (size r)
      | .inl s => ⟨s.val,s.property.1.symm⟩
      | .inr s => ⟨flip s.val,(flip_size s.val).trans s.property.1.symm⟩
    have dis {s t : Side r} (e : s.val = flip t.val) : False := by
      have hs := s.property.2
      have ht := t.property.2
      rw [e] at hs
      dsimp [flip] at hs
      omega
    have b : Function.Bijective f := by
      constructor
      · rintro (s|s) (t|t) e
        · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : All (size r) => z.val) e))
        · exact (dis (s:=s) (t:=t) (congrArg Subtype.val e)).elim
        · exact (dis (s:=t) (t:=s) (congrArg Subtype.val e.symm)).elim
        · have eq : flip s.val = flip t.val := congrArg Subtype.val e
          have ee := congrArg flip eq
          simp [flip] at ee
          exact congrArg Sum.inr (Subtype.ext (T.ext ee.1 ee.2.1 ee.2.2))
      · rintro ⟨s,e⟩
        have := norm_mod s
        by_cases j : 3 ∣ r.a-r.b-(s.a-s.b)
        · exact ⟨.inl ⟨s,e.symm,j⟩,rfl⟩
        · exact ⟨.inr ⟨flip s,by rw [flip_size,e],by
            dsimp [flip]
            have hr : (r.a-r.b)%3=1 ∨ (r.a-r.b)%3=2 := by omega
            have hs : (s.a-s.b)%3=1 ∨ (s.a-s.b)%3=2 := by omega
            rcases hr with hr|hr <;> rcases hs with hs|hs <;> omega⟩,
            Subtype.ext (show flip (flip s) = s by simp [flip])⟩
    rw [← Nat.card_eq_of_bijective f b, Nat.card_sum, Nat.cast_add]
    ring

theorem weighted_identity [Fintype I] {r : T} {F : I → Form} (pr : Prim r)
    (pos : 0 < size r) (rep : Representatives (size r) F) :
    weight (size r) * (Nat.card (All (size r)) : ℚ) = 6 * hurwitz F := by
  have fin (i : I) : Finite (Targets r (F i)) := by
    apply Nat.finite_of_card_ne_zero
    intro h
    have j := mass pr pos (rep.good i)
    rw [h,zero_mul] at j
    contradiction
  let _ : ∀ i, Fintype (Targets r (F i)) := fun _ => Fintype.ofFinite _
  have hf : Finite (Side r) := Finite.of_surjective _ (class_bijection pr rep).2
  rw [side_weight hf,side_card pr pos rep]

end HexagonForms
