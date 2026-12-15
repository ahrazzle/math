module
public import GroemerDisks.Outside
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

theorem steps_to_ten {n : ℕ} (hl : 8 ≤ n) (hu : n ≤ 10) :
    bestSteps n ≤ 8 ∧ (n=8 → bestSteps n ≤ 7) := by
  have low := (threshold_bounds (show 2 ≤ n by omega)).1
  have lt : threshold n ≤ 8 := by
    by_contra! h
    have h' := Nat.pow_le_pow_left (show 11 ≤ threshold n+2 by omega) 2
    omega
  have lt' : n=8 → threshold n ≤ 7 := by
    intro hn
    by_contra! h
    have h' := Nat.pow_le_pow_left (show 10 ≤ threshold n+2 by omega) 2
    omega
  have h0 : (threshold n + 3)^2 + 3 < 12*n+18 := by
    rcases hl.eq_or_lt with he|he
    · have h' := Nat.pow_le_pow_left (show threshold n+3 ≤ 10 by have := lt' he.symm; omega) 2
      omega
    have h' := Nat.pow_le_pow_left (show threshold n+3 ≤ 11 by omega) 2
    omega
  have h1 : ¬Exceptional n (threshold n) := by
    rintro ⟨j,m,he⟩
    have hh : 9 ≤ 9^(j+1) := by
      rw [pow_succ]
      have : 0 < (9:ℕ)^j := by positivity
      omega
    have he' := Nat.mul_le_mul hh (show 2 ≤ 3*m+2 by omega)
    omega
  rw [bestSteps,ite_eq_right h1]
  exact ⟨lt,lt'⟩

theorem ten_count {n b m t d e k : ℕ} (hl : 8 ≤ n) (hu : n ≤ 10)
    (hs : n ≤ m+b) (he : t+b+2=2*n) (hp : e+m ≤ m*m)
    (hg : 3 ≤ m → e+12 ≤ 6*m) (hf : 0<t → 2*d+3 ≤ 3*t+e)
    (ho : d ≤ t+e) (hk : k ≤ 8) (hx : n=8 → k ≤ 7)
    (hc : b+12*m ≤ k+2*d) : k ≤ b := by
  by_contra! h
  have ht : 0<t := by omega
  specialize hf ht
  rcases lt_or_ge m 3 with hm|hm
  · rcases show m=0 ∨ m=1 ∨ m=2 by omega with rfl|rfl|rfl <;> omega
  specialize hg hm
  omega

/-- The coordinate inequality through ten sites. There is no geometric
input beyond the sites, separation and the two cardinality bounds. -/
theorem through_ten (hs : separated S) (hn : 2 ≤ S.card) (hu : S.card ≤ 10) :
    candidate S.card (bestSteps S.card) + π ≤ objective S ∧
    (objective S = candidate S.card (bestSteps S.card) + π ↔ UnitMesh S (bestSteps S.card)) := by
  rcases lt_or_ge S.card 8 with hl|hl
  · exact through_seven hs hn (by omega)
  have hne := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨h,ts,cut,kept,out,g,c,r,_,he⟩ := construct hs hn (.refl _)
  rcases lt_or_ge (candidate S.card (bestSteps S.card) + π) (objective S) with hlt|hc
  · exact ⟨hlt.le,fun h => False.elim (hlt.ne' h),UnitMesh.value hne⟩
  let A := interior S out
  have ha : A ⊆ S := fun _ h => (inside_iff.mp h).1
  have hp := hits_max r.balance (Finset.Subset.refl A)
  have hg := planar_hits g hs r.balance ha
  have hf : 0 < kept.length → 2*hits A S (arcs kept)+3 ≤
      3*kept.length+hits A A (arcs kept) := by
    intro ht
    rw [← exact_hits]
    exact Nat.add_le_add_left (outside_three r.balance (Finset.Subset.refl A) ht) _
  have hcost := r.obstruction g c hs hn hc (Finset.Subset.refl A)
  have hm := (interior_size r.balance).1
  obtain ⟨hk,hk'⟩ := steps_to_ten hl hu
  have le := ten_count hl hu hm he hp hg hf (hit_once kept A) hk hk' hcost
  obtain ⟨a,b⟩ := r.lower g c hs hne (.refl _) le
  exact ⟨a,fun h => ⟨_,ts,g,c,(b h.le).2⟩,UnitMesh.value hne⟩

end GroemerDisks.Plane.Net
end

