module
public import GroemerDisks.OuterCount
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

theorem inside_exact (hi : Inside I ts) :
    (∑ x ∈ I, (ts.map (angleAt x)).sum) =
      hits I S (arcs ts) * (π/3) := by
  induction ts with
  | nil => simp [arcs,hits]
  | cons a l ih =>
    have h1 := hi (a.p,a.q) (by simp [Panel.arcs])
    have h2 := hi (a.q,a.r) (by simp [Panel.arcs])
    specialize ih (fun e he => hi e (List.mem_append_right _ he))
    have hp : a.p ∈ I := h1.1
    have hq : a.q ∈ I := h1.2
    have hr : a.r ∈ I := h2.2
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,arcs_cons,hits_append,ih,
      Nat.cast_add]
    have he : (∑ x ∈ I, angleAt x a)=π := by
      simp only [angleAt,markAt,sum_add_distrib,sum_ite_eq,hp,hq,hr,ite_true]
      linarith [a.t.sum]
    have hc : hits I S a.arcs=3 := by
      simp [hits,Panel.arcs,hp,hq,hr,a.cell.first,a.cell.second,a.cell.third]
    rw [he,hc]; push_cast; ring

theorem hits_perm (I B : Finset ℂ) {l k : List Arc} (p : l.Perm k) :
    hits I B l = hits I B k := (p.filter _).length_eq

theorem layer_price (a : Patch U ts w) (hi : Middle U ts w = I)
    {old kept : List (Panel S h)} (p : ts.Perm (old++kept)) (h : Inside I kept) :
    ((6*I.card - hits I S (arcs ts) : ℕ):ℝ)*(π/3) ≤ errSum (tris old) := by
  have hh := Finset.sum_le_sum (s:=I) (fun x hx =>
    full_turn a.bal (a.interior (hi.symm ▸ hx)) (middle_iff.mp (hi.symm ▸ hx)).2.2)
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  have pe (x : ℂ) := (p.map (angleAt x)).sum_eq
  simp only [pe,List.map_append,List.sum_append,sum_add_distrib,inside_exact h] at hh
  rcases le_total (hits I S (arcs ts)) (6*I.card) with l|l
  · have hperm : (arcs ts).Perm (arcs old ++ arcs kept) := by
      unfold arcs; rw [← List.flatMap_append]; exact p.flatMap_right _
    rw [Nat.cast_sub l,hits_perm _ _ hperm,hits_append]
    push_cast
    linarith [marked_sum old I]
  rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero,zero_mul]
  exact err_nonneg _

theorem sum_error {old kept : List (Panel S h)} (p : ts.Perm (old++kept)) :
    errSum (tris ts) = errSum (tris old) + errSum (tris kept) := by
  have hh := ((p.map fun a => a.t.face).map Face.dev).sum_eq
  rw [List.map_append,List.map_append,List.sum_append] at hh
  exact hh

theorem Patch.nonempty_word (a : Patch U ts w) (hm : (Middle U ts w).Nonempty) :
    w ≠ [] := by
  rintro rfl
  obtain ⟨x,hx⟩ := hm
  obtain ⟨q,hq⟩ := interior_fan a.bal (a.interior hx) (middle_iff.mp hx).2.2
  have hp : 0 < ts.length := by
    cases ts with
    | nil => simp [arcs] at hq
    | cons => simp
  have hc := a.bal.sum cross
  simp only [graph,List.map_nil,List.append_nil] at hc
  have hf := flip_cross (arcs ts)
  rw [List.map_map] at hf
  have he : ((arcs ts).map cross).sum= -((arcs ts).map cross).sum := hc.trans hf
  rw [internal_area] at he
  linarith [surface_pos hp]

theorem Patch.shrink (a : Patch U ts w) (hm : (Middle U ts w).Nonempty) :
    (Middle U ts w).card < U.card := by
  apply card_lt_card
  refine ⟨middle_sub,?_⟩
  intro sub
  obtain ⟨⟨p,q⟩,he⟩ := List.exists_mem_of_ne_nil w (a.nonempty_word hm)
  have hp := (a.both (q,p) (List.mem_append_right _ ((mem_flip _).mpr he))).2
  exact (middle_iff.mp (sub hp)).2.1 (List.mem_map.mpr ⟨_,he,rfl⟩)

theorem no_middle (a : Patch U ts w) (hn : U.Nonempty) {b : ℕ} (hb : Price U ts w b)
    (hm : ¬(Middle U ts w).Nonempty) : U.card ≤ b ∨ U.card=1 ∧ b=0 := by
  unfold Price at hb
  have hu := card_pos.mpr hn
  let Z := U.filter fun x => ¬Occupied ts w x
  have cover : U ⊆ Z ∪ roots w := by
    intro p hp
    by_cases h : Occupied ts w p
    · have hx : p ∈ w.map Prod.fst := by_contra fun h' =>
        hm ⟨p,middle_iff.mpr ⟨hp,h',h⟩⟩
      exact mem_union_right _ (List.mem_toFinset.mpr hx)
    exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
  have hsize := (card_le_card cover).trans (card_union_le ..)
  have hw := roots_le w
  by_cases he : ∃ x ∈ U, Occupied ts w x
  · obtain ⟨x,hx,ho⟩ := he
    let f := fun p => if p ∈ Z then p else x
    have mono : Mono (graph ts w) f := by
      rintro ⟨p,q⟩ he
      have np : p ∉ Z := fun h => (mem_filter.mp h).2 ⟨q,he⟩
      have nq : q ∉ Z := fun h => (mem_filter.mp h).2 ⟨p,a.bal.flip _ he⟩
      simp [f,np,nq]
    have sub : insert x Z ⊆ U.image f := by
      intro p hp
      rcases mem_insert.mp hp with rfl|hh
      · exact mem_image.mpr ⟨_,hx,by simp [f]⟩
      exact mem_image.mpr ⟨p,(mem_filter.mp hh).1,by simp [f,hh]⟩
    have hh := card_le_card sub
    have no : x ∉ Z := fun h => (mem_filter.mp h).2 ho
    rw [card_insert_of_notMem no] at hh
    have := a.chi f mono
    omega
  have mono : Mono (graph ts w) id := by
    rintro ⟨p,q⟩ hp
    exact False.elim (he ⟨p,a.sites _ hp,q,hp⟩)
  have hh := a.chi id mono
  rw [Finset.image_id] at hh
  omega

end GroemerDisks.Plane.Net
end

