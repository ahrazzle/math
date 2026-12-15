module
public import GroemerDisks.Ten
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {ts cut kept : List (Panel S h)} {w out : List Arc}

theorem sorted_rim (hn : 2 ≤ S.card) : ∃ w : List Arc, w.Perm (rim S) ∧ Sorted (w.map vec) := by
  obtain ⟨h,g⟩ := regular_exists S
  let le := fun a b : Arc => decide ((vec a).arg ≤ (vec b).arg)
  have hp := List.mergeSort_perm (rim S) le
  refine ⟨_,hp,?_,?_⟩
  · intro he
    have hl := congrArg List.length he
    rw [List.length_map,hp.length_eq,List.length_nil] at hl
    have := rim_length g hn
    omega
  rw [List.pairwise_map,List.pairwise_map]
  have aux := List.pairwise_mergeSort (le:=le)
    (by simp only [le,decide_eq_true_eq]; exact fun _ _ _ x y => x.trans y)
    (by intro a b; simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _)
    (rim S)
  simpa only [le,decide_eq_true_eq] using aux

/-- At most one step below the usual threshold, rounding alone handles
the exceptional obstruction. This lemma still needs a gluing of the
remaining faces, but no information about inner layers. -/
theorem Reduced.close (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : 2 ≤ S.card) (hw : w.Perm (rim S)) (sw : Sorted (w.map vec))
    (r : Reduced ts w cut kept out) (glue : Assembly (kept.map Panel.t) (out.map vec))
    (hnear : threshold S.card ≤ out.length + 1)
    (hc : objective S ≤ candidate S.card (threshold S.card+1) + π) :
    bestSteps S.card ≤ out.length := by
  obtain ⟨a,l,hf,hcut⟩ := r.changes.lifted sw.lifted
  rw [List.append_nil] at hcut
  have hp := rehead glue.toPaved (edge_all _) hf
  let fs := (kept.map Panel.t).map Tri.tile
  have he : faces fs = tris kept := by simp [fs,tris,faces,Function.comp_def,Tri.tile]
  have hl : (a::l).length=out.length := by rw [← hf.length_eq,List.length_map]
  have hn' := Finset.card_pos.mp (show 0<S.card by omega)
  have hE := r.euler g c hn' hw
  have hw' := r.balance.length hs
  have hcut' : Cuts ((tris cut).reverse) (exterior a l) := by
    simpa only [tris,List.map_reverse,List.map_map,Function.comp_def] using hcut
  have ht := hcut'.account
  simp only [areaSum,stretchSum,List.map_reverse,List.sum_reverse] at ht
  change 2*(2-√3)*debt (exterior a l) ≤ areaSum (tris cut) - stretchSum (tris cut) ∧
    (areaSum (tris cut) - stretchSum (tris cut) ≤ 2*(2-√3)*debt (exterior a l) →
      (tris cut).reverse=[]) at ht
  rw [← surface_eq] at ht
  have hg := grouped_area (r.paired g)
  have hEuler : ((tris kept).length:ℝ)+out.length+2=2*(S.card:ℝ) := by
    rw [tris,List.length_map]
    exact_mod_cast hE
  have hr : candidate S.card out.length =
      (tris kept).length*√3 + 2*(out.length:ℝ) := by
    unfold candidate alpha
    linarith [congrArg (fun x => x*√3) hEuler]
  have hhi : candidate S.card (threshold S.card + 1) ≤
      candidate S.card out.length + 2*alpha := by
    have hv : (threshold S.card:ℝ) ≤ out.length+1 := by exact_mod_cast hnear
    simp only [candidate,Nat.cast_add,Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_left hv alpha_pos.le]
  rw [r.identity g c hw] at hc
  rw [hr] at hhi
  have bound : scale*errSum (tris kept) + debt (exterior a l) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*alpha from mul_pos (by norm_num) alpha_pos)
    rw [mul_add,← mul_assoc,alpha,rate]
    unfold alpha at hhi
    linarith [ht.1]
  have formrep : ∃ x y z : ℤ, ((a::l).length:ℤ)^2-6*fs.length=form x y z := by
    rcases bound.eq_or_lt with h|h
    · have tight : β*errSum (tris kept) + 2*(2-√3)*debt (exterior a l)=2*alpha := by
        have hh := congrArg (fun x => 2*alpha*x) h
        rw [mul_add,← mul_assoc,alpha,rate,mul_one] at hh
        exact hh
      have ha := ht.2 (by linarith [ht.1])
      rw [ha] at hcut'
      have hd := hcut'.account.1
      simp only [areaSum,stretchSum,List.map_nil,List.sum_nil,sub_zero] at hd
      have hz : debt (exterior a l) ≤ 0 :=
        nonpos_of_mul_nonpos_right hd (show 0 < 2*alpha from mul_pos (by norm_num) alpha_pos)
      have eq := face_slack (r.paired g) (by linarith [ht.1])
      apply round_limit hp
      · rw [he]
        linarith [debt_nonneg (exterior a l)]
      · exact hz
      · rw [lengths_agree hf,hl]
        linarith [ht.1]
      intro u hu
      apply eq
      rw [← he]
      exact List.mem_map_of_mem hu
    apply round_small hp
    rw [he]; exact h
  simp only [hl,fs,List.length_map] at formrep
  obtain ⟨hcp,hx⟩ := repr_bound (n:=S.card) hE formrep
  have low := floor_bound (threshold_bounds hn).1 hcp
  rw [bestSteps]
  split
  · by_contra! hn
    rw [show out.length=threshold S.card by omega] at hx
    contradiction
  exact low

end GroemerDisks.Plane.Net
end

