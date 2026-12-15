module
public import GroemerDisks.Leaves
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def outer (U : Finset ℂ) (ts : List (Panel S h)) (w : List Arc) :=
  (arcs ts).filter (exteriorArc (Middle U ts w))

theorem cover_basic : U ⊆ Middle U ts w ∪ tiny U (graph ts w) ∪ roots w := by
  intro p hp
  by_cases hr : p ∈ w.map Prod.fst
  · exact mem_union_right _ (List.mem_toFinset.mpr hr)
  apply mem_union_left
  by_cases ho : Occupied ts w p
  · exact mem_union_left _ (middle_iff.mpr ⟨hp,hr,ho⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hp,fun x _ h _ => False.elim (ho ⟨x,h⟩),
    fun x h => False.elim (ho ⟨x,h⟩)⟩)

theorem cover_sharp (g : Regular S h) (a : Patch U ts w) :
    U ⊆ Middle U ts w ∪ tiny U (graph ts w) ∪ roots (outer U ts w) ∪
      roots (busy w) ∪ ((busy w).map Prod.snd).toFinset := by
  intro p hp
  rcases mem_union.mp (cover_basic (ts:=ts) (w:=w) hp) with h|h
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
  obtain ⟨⟨x,q⟩,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have hx : x ∉ Middle U ts w := fun hm => (middle_iff.mp hm).2.1 (List.mem_toFinset.mp h)
  have hq : q ∉ Middle U ts w := fun hm => (middle_iff.mp hm).2.1
    (a.bal.ends.mem_iff.mpr (List.mem_map.mpr ⟨_,he,rfl⟩))
  have hh : (x,q) ∈ graph ts w := a.bal.flip (q,x) (List.mem_append_right _
    ((mem_flip _).mpr he))
  rcases List.mem_append.mp hh with ha|ha
  · have ho : (x,q) ∈ outer U ts w := List.mem_filter.mpr
      ⟨ha,(show exteriorArc (Middle U ts w) (x,q)=true from by simp [exteriorArc,hx,hq])⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,ho,rfl⟩))))
  have hr := (mem_flip _).mp ha
  by_cases dx : 2 ≤ mult w x
  · have hb : (x,q) ∈ busy w := List.mem_filter.mpr ⟨he,decide_eq_true dx⟩
    exact mem_union_left _ (mem_union_right _ (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨_,hb,rfl⟩)))
  by_cases dq : 2 ≤ mult w q
  · have hb : (q,x) ∈ busy w := List.mem_filter.mpr ⟨hr,decide_eq_true dq⟩
    exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hb,rfl⟩))
  have l := light_bridge g a (by omega) he hr
  have l' := light_bridge g a (by omega) hr he
  have ht : x ∈ tiny U (graph ts w) :=
    mem_filter.mpr ⟨hp,l,fun y hy => by rw [l y q hy hh]; exact l'⟩
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ ht)))

theorem roots_le (w : List Arc) : (roots w).card ≤ w.length := by
  simpa only [roots,List.length_map] using (w.map Prod.fst).toFinset_card_le

/-- Counting the distinct boundary sites with the Euler allowance for
disconnected layers, including singleton and isolated two-site components. -/
theorem outer_count (g : Regular S h) (a : Patch U ts w) {b : ℕ}
    (hb : Price U ts w b) (hm : (Middle U ts w).Nonempty) :
    U.card ≤ (Middle U ts w).card + b ∧
    6*U.card ≤ 6*(Middle U ts w).card+4*b+w.length+(outer U ts w).length := by
  let M := Middle U ts w
  let D := tiny U (graph ts w)
  let O := roots (outer U ts w)
  let J := roots (busy w)
  let K := ((busy w).map Prod.snd).toFinset
  have h1 := (card_le_card (cover_basic (U:=U) (ts:=ts) (w:=w))).trans (card_union_le ..)
  have h2 := (card_le_card (cover_sharp g a)).trans (card_union_le ..)
  have h3 := card_union_le M D
  have h4 := card_union_le (M ∪ D) O
  have h5 := card_union_le (M ∪ D ∪ O) J
  have h6 : K.card ≤ (busy w).length := by
    simpa only [List.length_map] using ((busy w).map Prod.snd).toFinset_card_le
  have h7 := tiny_cost a hm
  have h8 := busy_count w
  have h9 := roots_le (outer U ts w)
  have h10 := roots_le (busy w)
  have h11 := roots_le w
  unfold Price at hb
  dsimp only [M,D,O,J,K] at *
  constructor <;> omega

end GroemerDisks.Plane.Net
end

