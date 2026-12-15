module
public import GroemerDisks.ShortBoundary
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {ts cut kept : List (Panel S h)} {w out : List Arc}

/-- What is still needed of the interior layers, as one inequality. -/
def Reach (kept : List (Panel S h)) (out : List Arc) : Prop :=
  (threshold S.card:ℝ) ≤ out.length + scale*errSum (tris kept)

theorem reach_of_peels (hn : 2 ≤ S.card) {r : ℕ}
    (hl : Peels S.card out.length r (tris kept)) : Reach kept out := by
  obtain ⟨layers,price⟩ := peel_bounds hl
  have he := floor_bound (threshold_bounds hn).1 (isoperimetric layers)
  have hc : (threshold S.card:ℝ) ≤ out.length+(r:ℝ) := by exact_mod_cast he
  have hp := mul_le_mul_of_nonneg_left price scale_pos.le
  unfold Reach
  linarith [congrArg (fun x => x*(r:ℝ)) scale_pi]

theorem Reduced.budget (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : 2 ≤ S.card) (hw : w.Perm (rim S)) (r : Reduced ts w cut kept out)
    {k : ℕ} (hc : objective S ≤ candidate S.card k + π) :
    (out.length:ℝ)+2*(scale*errSum (tris kept)) ≤ k := by
  have hh := r.estimate g c hs (Finset.card_pos.mp (by omega)) hw
  have ht := (removal_price cut r.angles).1
  apply le_of_mul_le_mul_left _ alpha_pos
  rw [← rate] at hh
  unfold candidate at hh hc
  unfold alpha at hh hc ⊢
  linarith

/-- The gluing condition is confined to two counts at exceptional sizes. -/
def GlueIfNeeded (kept : List (Panel S h)) (out : List Arc) : Prop :=
  Exceptional S.card (threshold S.card) →
  threshold S.card ≤ out.length+1 → out.length ≤ threshold S.card →
  Assembly (kept.map Panel.t) (out.map vec)

def Claim (S : Finset ℂ) : Prop :=
  candidate S.card (bestSteps S.card)+π ≤ objective S ∧
  (objective S=candidate S.card (bestSteps S.card)+π ↔ UnitMesh S (bestSteps S.card))

theorem Reduced.finish (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : 2 ≤ S.card) (hw : w.Perm (rim S)) (sw : Sorted (w.map vec))
    (r : Reduced ts w cut kept out)
    (reach : out.length < threshold S.card → Reach kept out)
    (glue : GlueIfNeeded kept out) : Claim S := by
  have nonempty := Finset.card_pos.mp (show 0<S.card by omega)
  rcases lt_or_ge (candidate S.card (bestSteps S.card) + π) (objective S) with hlt|hc
  · exact ⟨hlt.le,fun h => False.elim (hlt.ne' h),UnitMesh.value nonempty⟩
  have budget := r.budget g c hs hn hw hc
  have bound : bestSteps S.card ≤ out.length := by
    by_contra! low
    by_cases ex : Exceptional S.card (threshold S.card)
    · have hbest : bestSteps S.card=threshold S.card+1 := by rw [bestSteps,ite_eq_left ex]
      rw [hbest] at budget hc low
      push_cast at budget
      have hnear : threshold S.card ≤ out.length+1 := by
        rcases lt_or_ge out.length (threshold S.card) with h|h
        · have step := reach h
          unfold Reach at step
          have le : (threshold S.card:ℝ) ≤ out.length+1 := by linarith
          exact_mod_cast le
        omega
      have hclose := r.close g c hs hn hw sw (glue ex hnear (by omega)) hnear hc
      omega
    rw [bestSteps,ite_eq_right ex] at budget low
    have step := reach low
    unfold Reach at step
    have le : (threshold S.card:ℝ) ≤ out.length := by linarith
    exact low.not_ge (by exact_mod_cast le)
  obtain ⟨a,b⟩ := r.lower g c hs nonempty hw bound
  exact ⟨a,fun h => ⟨_,ts,g,c,(b h.le).2⟩,UnitMesh.value nonempty⟩

/-- The two outstanding conditions only concern the result of a
construction that Lean already proves exists for every allowed input. -/
theorem reduce_all (hs : separated S) (hn : 2 ≤ S.card) :
    ∃ (h : Height) (ts cut kept : List (Panel S h)) (w out : List Arc),
      Regular S h ∧ Complete ts ∧ w.Perm (rim S) ∧ Sorted (w.map vec) ∧
      Reduced ts w cut kept out ∧ LocalTest (kept.map Panel.t) ∧
      kept.length+out.length+2=2*S.card ∧
      ((out.length < threshold S.card → Reach kept out) → GlueIfNeeded kept out → Claim S) := by
  obtain ⟨w,hw,sw⟩ := sorted_rim hn
  obtain ⟨h,ts,cut,kept,out,g,c,r,lt,he⟩ := construct hs hn hw
  exact ⟨h,ts,cut,kept,w,out,g,c,hw,sw,r,lt,he,r.finish g c hs hn hw sw⟩

/-- At 121 sites, a hypothetical strict improvement with a glued boundary
must have at most 34 edges even after all the trims. -/
theorem first_short (hs : separated S) (hn : S.card=121)
    (g : Regular S h) (c : Complete ts) (hw : w.Perm (rim S)) (sw : Sorted (w.map vec))
    (r : Reduced ts w cut kept out)
    (glue : Assembly (kept.map Panel.t) (out.map vec))
    (hc : objective S < 74+203*√3+π) : out.length ≤ 34 := by
  by_contra! bad
  have hx : threshold S.card = 36 := by
    rw [hn]
    have ha : 38 ≤ Nat.sqrt (12*121-4) := Nat.le_sqrt'.mpr (by decide)
    have hb : Nat.sqrt (12*121-4) < 39 := Nat.sqrt_lt'.mpr (by decide)
    unfold threshold
    omega
  have ex : Exceptional S.card (threshold S.card) := ⟨0,2,by rw [hx,hn]; decide⟩
  have ht := r.close g c hs (by omega) hw sw glue (by omega) (by
    rw [hx,hn,show 36+1=37 by rfl,first_value]
    exact hc.le)
  rw [bestSteps,ite_eq_left ex,hx] at ht
  have hh := (r.lower g c hs (Finset.card_pos.mp (by omega)) hw ht).1
  rw [hn,show 36+1=37 by rfl,first_value] at hh
  exact hc.not_ge hh

end GroemerDisks.Plane.Net
end

