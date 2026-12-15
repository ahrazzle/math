module
public import GroemerDisks.Heat
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

theorem Patch.next (g : Regular S h) (a : Patch U ts w) (hm : (Middle U ts w).Nonempty)
    {b : ℕ} (hb : Price U ts w b) :
    ∃ (kept : List (Panel S h)) (v : List Arc) (c k : ℕ),
      Patch (Middle U ts w) kept v ∧ Price (Middle U ts w) kept v c ∧
      U.card ≤ (Middle U ts w).card+b ∧ c+6 ≤ b+k ∧
      k*(π/3) + errSum (tris kept) ≤ errSum (tris ts) := by
  let I := Middle U ts w
  obtain ⟨old,kept,v,perm,hi,child,cnt⟩ := a.strip g middle_sub a.missing
  obtain ⟨c,hc⟩ := child.price hm
  obtain ⟨size,edge⟩ := outer_count g a hb hm
  refine ⟨kept,v,c,6*I.card-hits I S (arcs ts),child,hc,size,?_,?_⟩
  · have hE := exact_hits ts I
    rw [a.internal_count] at cnt
    unfold Price at hb hc
    unfold outer at edge
    unfold I at *
    omega
  rw [sum_error perm]
  exact add_le_add_left (layer_price a rfl perm hi) _

/-- The recursive planar estimate for genuine finite point data. It holds
even when a layer has multiple connected components, with the allowance
3n-3-E computed from the whole surviving graph. -/
theorem layers_of_patch (g : Regular S h) {U : Finset ℂ}
    {ts : List (Panel S h)} {w : List Arc} {b : ℕ} (a : Patch U ts w)
    (hn : U.Nonempty) (hb : Price U ts w b) :
    ∃ r, Layers U.card b r ∧ (r:ℝ)*(π/3) ≤ errSum (tris ts) := by
  by_cases hm : (Middle U ts w).Nonempty
  · obtain ⟨ks,v,c,k,child,price,sz,step,cost⟩ := a.next g hm hb
    obtain ⟨r,l,he⟩ := layers_of_patch g child hm price
    have small := a.shrink hm
    refine ⟨k+r,?_,?_⟩
    · have hle : U.card - (Middle U ts w).card ≤ b := by omega
      have hL := Layers.peel l hle step
      rw [Nat.sub_add_cancel small.le] at hL
      exact hL
    rw [Nat.cast_add,add_mul]
    linarith
  refine ⟨0,?_,by simpa using err_nonneg (tris ts)⟩
  rcases no_middle a hn hb hm with h|⟨h,rfl⟩
  · exact .outside _ _ h
  rw [h]
  exact .point
termination_by U.card
decreasing_by exact a.shrink hm

/-- No shape, gluing or fan hypothesis. The Euler count suffices together
with the component inequality for the actual trimmed drawing. -/
theorem Patch.reach (g : Regular S h) (hn : 2 ≤ S.card) (a : Patch S ts w)
    (he : ts.length + w.length + 2 = 2*S.card) : Reach ts w := by
  have hp : Price S ts w w.length := by unfold Price; omega
  obtain ⟨r,l,price⟩ := layers_of_patch g a (Finset.card_pos.mp (by omega)) hp
  have he := floor_bound (threshold_bounds hn).1 (isoperimetric l)
  have hc : (threshold S.card:ℝ) ≤ w.length+(r:ℝ) := by exact_mod_cast he
  have hpay := mul_le_mul_of_nonneg_left price scale_pos.le
  unfold Reach
  linarith [congrArg (fun x => x*(r:ℝ)) scale_pi]

end GroemerDisks.Plane.Net
end

