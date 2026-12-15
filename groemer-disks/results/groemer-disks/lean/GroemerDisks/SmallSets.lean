module
public import GroemerDisks.Curvature
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {ts kept cut : List (Panel S h)} {out : List Arc}

/-- A numerical obstruction for any proposed lower-bound violation, using
any subset of sites that remain interior after the removals. -/
theorem Reduced.obstruction (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : 2 ≤ S.card) (r : Reduced ts (rim S) cut kept out)
    {k : ℕ} (hc : objective S ≤ candidate S.card k + π) {A : Finset ℂ}
    (ha : A ⊆ interior S out) :
    out.length + 12*A.card ≤ k + 2*hits A S (arcs kept) := by
  have hb := r.estimate g c hs (Finset.card_pos.mp (by omega)) (.refl _)
  have hs0 := (removal_price cut r.angles).1
  have ho := fun x hx => r.sites x (c.occupied g hn hx)
  have ht := mul_le_mul_of_nonneg_left (curvature r.balance ho ha)
    (show 0 ≤ β by linarith [beta_bounds.1])
  have hpi (x : ℝ) : β * (x*(π/3)) = 2*alpha*x := by
    unfold alpha
    linarith [congrArg (· * x) beta_pi]
  rw [mul_add,hpi,hpi] at ht
  have he : (out.length:ℝ)+12*A.card ≤ (k:ℝ)+2*hits A S (arcs kept) := by
    apply le_of_mul_le_mul_left _ alpha_pos
    unfold candidate at hb hc
    linarith
  exact_mod_cast he

/-- The test in terms of four integer counts. Here m is the number of
interior sites, and D counts the directed triangle sides from these sites. -/
theorem small_count {n b t m D k : ℕ}
    (hb : 2 ≤ b) (hs : n ≤ m+b) (hm : m ≤ n) (hn : 2 ≤ n) (hu : n ≤ 7)
    (he : t+b+2=2*n) (hd : D+m ≤ m*n) (hp : 2*D+m ≤ 3*t+m*m)
    (hk : k ≤ n) (hx : n=7 → k ≤ 6) (hc : b+12*m ≤ k+2*D) :
    k ≤ b := by
  rcases lt_or_eq_of_le hu with hl|rfl
  · have h : m*n ≤ 6*m := by nlinarith
    omega
  have : k ≤ 6 := hx rfl
  have hm' : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 := by omega
  rcases hm' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem small_steps {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 7) :
    bestSteps n ≤ n ∧ (n=7 → bestSteps n ≤ 6) := by
  have low := (threshold_bounds hn).1
  have lt : threshold n ≤ 6 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show 9 ≤ threshold n+2 by omega) 2
    omega
  have le : threshold n ≤ n := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show n+3 ≤ threshold n+2 by omega) 2
    have hsq : 12*n ≤ (n+3)^2+3 := by
      rcases show n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 by omega with
        rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    omega
  have h0 : (threshold n + 3)^2 + 3 < 12*n+18 := by nlinarith
  have h1 : ¬Exceptional n (threshold n) := by
    rintro ⟨j,m,he⟩
    have hh : 9 ≤ 9^(j+1) := by
      rw [pow_succ]
      have : 0 < (9:ℕ)^j := by positivity
      omega
    have he' := Nat.mul_le_mul hh (show 2 ≤ 3*m+2 by omega)
    omega
  rw [bestSteps,ite_eq_right h1]
  exact ⟨le,fun _ => lt⟩

/-- A theorem on finite point sets, without any input drawing, construction
or restrictions on the hull. Equality is an iff in the same setting. -/
theorem through_seven (hs : separated S) (hn : 2 ≤ S.card) (hu : S.card ≤ 7) :
    candidate S.card (bestSteps S.card) + π ≤ objective S ∧
    (objective S = candidate S.card (bestSteps S.card) + π ↔ UnitMesh S (bestSteps S.card)) := by
  have hne := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨h,ts,cut,kept,out,g,c,r,_,he⟩ := construct hs hn (.refl _)
  rcases lt_or_ge (candidate S.card (bestSteps S.card) + π) (objective S) with hlt|hc
  · exact ⟨hlt.le,fun h => False.elim (hlt.ne' h),UnitMesh.value hne⟩
  let A := interior S out
  have ha : A ⊆ S := fun _ h => (inside_iff.mp h).1
  have hd := hits_max r.balance ha
  have hp := hits_max r.balance (Finset.Subset.refl A)
  have hx := hit_twice kept A
  have hcost := r.obstruction g c hs hn hc (Finset.Subset.refl A)
  obtain ⟨hm,hm'⟩ := interior_size r.balance
  obtain ⟨hk,hk'⟩ := small_steps hn hu
  have hb : 2 ≤ out.length := by rw [r.count]; have := rim_length g hn; omega
  have le := small_count hb hm hm' hn hu he hd (by dsimp [A] at *; omega) hk hk' hcost
  obtain ⟨a,b⟩ := r.lower g c hs hne (.refl _) le
  exact ⟨a,fun h => ⟨_,ts,g,c,(b h.le).2⟩,UnitMesh.value hne⟩

end GroemerDisks.Plane.Net
end

