module
public import GroemerDisks.Represent
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

theorem two_steps : bestSteps 2 = 2 := by
  have hu := (small_steps (n:=2) (by decide) (by decide)).1
  have hl := Arithmetic.range_steps (n:=2)
  have ht := floor_bound (L:=2) (show (2+2)^2+3 < 12*(2:ℕ) by decide)
    (threshold_bounds (n:=2) (by decide)).2
  omega

theorem pair_formula (hs : separated S) (hp : p ≠ q) (he : S = {p,q}) :
    hullArea S=0 ∧ hullLength S=2*dist p q := by
  have hn : S.card = 2 := Finset.card_eq_two.mpr ⟨p,q,hp,he⟩
  obtain ⟨h,g⟩ := regular_exists S
  obtain ⟨ts,c⟩ := panels_exist g hs
  have hh := c.euler g (Finset.card_pos.mp (by omega))
  have hu := rim_length g (by omega)
  have hl : (rim S).length = 2 := by omega
  have ht : ts=[] := List.length_eq_zero_iff.mp (by omega)
  have hh' : ((rim S).map vec).map (fun e => ‖e‖) = (rim S).map (fun _ => dist p q) := by
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨a,b⟩ hab
    have hd := mem_rim.mp hab
    have h1 := hd.left
    have h2 := hd.right
    have h3 := hd.ne
    rw [he,Finset.mem_insert,Finset.mem_singleton] at h1 h2
    change ‖b-a‖=dist p q
    rw [← dist_eq_norm]
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> first | contradiction | rfl | apply dist_comm
  constructor
  · rw [c.area g,ht]
    simp [surface]
  rw [hullLength,perimeter,hh',List.map_const',hl,List.sum_replicate]
  simp [two_smul,two_mul]

theorem pair_witness : ∃ S : Finset ℂ, S.card=2 ∧ separated S ∧
    objective S=candidate 2 (bestSteps 2)+π := by
  let A : Finset ℂ := {0,2}
  have hne : (0:ℂ) ≠ 2 := by norm_num
  have hs : separated A := by
    intro a ha b hb hab
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | simp
  obtain ⟨h1,h2⟩ := pair_formula hs hne rfl
  refine ⟨A,Finset.card_eq_two.mpr ⟨_,_,hne,rfl⟩,hs,?_⟩
  rw [objective,h1,h2,two_steps,candidate,alpha]
  norm_num
  ring

end GroemerDisks.Plane.Net
end

