module
public import GroemerDisks.RimWalk
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

/-- Coordinate form of the sharp lower bound and rigidity assertion for
arbitrary finite systems of separated unit-disk centers. -/
theorem all_sites (hs : separated S) (hn : 2 ≤ S.card) : Claim S := by
  obtain ⟨h,g⟩ := regular_exists S
  obtain ⟨ts,c⟩ := panels_exist g hs
  obtain ⟨w,hw,sw,tour⟩ := sorted_walk g c hn
  have nonempty := Finset.card_pos.mp (show 0 < S.card by omega)
  have patch := (c.patch g nonempty).move (.refl _) hw.symm
  obtain ⟨cut,kept,out,r,a,t⟩ := reduce_walk ts w patch tour
    (by rw [hw.length_eq]; exact rim_length g hn)
  have reach := a.reach g hn (r.euler g c nonempty hw)
  have glued := a.assemble hs t
  exact r.finish g c hs hn hw sw (fun _ => reach) (fun _ _ _ => glued)

/-- No auxiliary drawing or combinatorial certificate in the inputs. -/
theorem disk_inequality (S : Finset ℂ) (hs : separated S) (hn : 2 ≤ S.card) :
    2*√3*((S.card:ℝ)-1) + (2-√3)*bestSteps S.card + π ≤
      hullArea S + hullLength S + π ∧
    (hullArea S + hullLength S + π =
      2*√3*((S.card:ℝ)-1) + (2-√3)*bestSteps S.card + π ↔ UnitMesh S (bestSteps S.card)) :=
  all_sites hs hn

theorem steps_121 : bestSteps 121=37 := by
  have hx : threshold 121 = 36 := by
    have ha : 38 ≤ Nat.sqrt (12*121-4) := Nat.le_sqrt'.mpr (by decide)
    have hb : Nat.sqrt (12*121-4) < 39 := Nat.sqrt_lt'.mpr (by decide)
    unfold threshold
    omega
  have ex : Exceptional 121 (threshold 121) := ⟨0,2,by rw [hx]; decide⟩
  rw [bestSteps,ite_eq_left ex,hx]

/-- The first exceptional lower bound, including arbitrary short hulls. -/
theorem all_121 (S : Finset ℂ) (hs : separated S) (hn : S.card=121) :
    74+203*√3+π ≤ objective S ∧ (objective S=74+203*√3+π ↔ UnitMesh S 37) := by
  have hh := all_sites hs (by omega)
  rw [Claim,hn,steps_121,first_value] at hh
  exact hh

end GroemerDisks.Plane.Net
end

