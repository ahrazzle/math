module
public import GroemerDisks.Wedge
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {e f j : Arc}

theorem between_angles {x y z : ℝ} (h : -π < y) (k : z ≤ π)
    (xz : x < z) (zy : y ≠ z) (xy : x ≠ y)
    (hs : 0 ≤ sin (y-x)) (ht : y ≤ z) :
    0 < sin (z-x) ∧ 0 < sin (y-z) ∨ x<y := by
  rcases lt_or_gt_of_ne xy with lt|gt
  · exact .inr lt
  left
  have hp : y+2*π-x ≤ π := by
    apply angle_span (by linarith) (by linarith)
    rw [show y+2*π-x=y-x+2*π by ring,sin_add_two_pi]; exact hs
  have hy := lt_of_le_of_ne ht zy
  refine ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),?_⟩
  rw [← sin_add_two_pi]
  exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

theorem sector_sines {x y z : ℝ} (hx : -π < x) (hy0 : y ≤ π) (h : -π < y) (k : z ≤ π)
    (xz : x < z) (xy : x ≠ y) (hs : 0 ≤ sin (y-x)) (hy : ¬(x < y ∧ y ≤ z)) :
    0 < sin (z-x) ∧ 0 < sin (y-z) := by
  rcases lt_or_gt_of_ne xy with l|l
  · have zy : z < y := lt_of_not_ge fun le => hy ⟨l,le⟩
    have bound : y-x ≤ π := by
      apply angle_span (by linarith) _ hs
      linarith
    exact ⟨sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  have yz : y<z := l.trans xz
  exact (between_angles h k xz yz.ne xy hs yz.le).resolve_right l.not_gt

theorem next_key (b : Balanced ts (rim S)) (he : e ∈ rim S) (hf : f ∈ rim S)
    (lt : key e < key f) :
    ∃ j ∈ rim S, j.1=e.2 ∧ key e < key j ∧ key j ≤ key f := by
  by_cases hl : LastOnLine S e
  · obtain ⟨j,hj,hp⟩ := List.mem_map.mp
      (b.ends.mem_iff.mpr (List.mem_map.mpr ⟨e,he,rfl⟩) : e.2 ∈ (rim S).map Prod.fst)
    have no (z : Arc) (hz : z ∈ rim S) (le : along (bearing e) e.2 ≤ along (bearing e) z.1) :
        bearing e ≠ bearing z := by
      intro h
      have hh := hl z.2 (edge_data hz).right (same_line he hz h).2
      have hs := (endpoint hz).2
      rw [← h] at hs
      linarith
    have hne := no j hj (by rw [hp])
    have hf' : bearing e < bearing f := by
      rcases key_lt.mp lt with l|⟨eq,_⟩
      · exact l
      exact False.elim (no f hf (after_parallel he hf lt eq) eq)
    have both : bearing e < bearing j ∧ bearing j ≤ bearing f := by
      by_contra bad
      have h0 := bend he hj hp
      rw [polar_det] at h0
      obtain ⟨a,c⟩ := sector_sines (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
        (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _) hf' hne
        (nonneg_of_mul_nonneg_right h0 (mul_pos (edge_norm he) (edge_norm hj))) bad
      apply no_between he hj hf hp
      · rw [polar_det]; exact mul_pos (mul_pos (edge_norm he) (edge_norm hf)) a
      rw [polar_det]; exact mul_pos (mul_pos (edge_norm hf) (edge_norm hj)) c
    refine ⟨j,hj,hp,key_lt.mpr (.inl both.1),Prod.Lex.le_iff.mpr ?_⟩
    change bearing j < bearing f ∨ bearing j=bearing f ∧ along (bearing j) j.1 ≤ along (bearing f) f.1
    rcases both.2.eq_or_lt with eq|l
    · refine .inr ⟨eq,?_⟩
      rw [← eq]
      exact first_on_line he hj hp hl hne _ (edge_data hf).left (same_line hj hf eq).1
    exact .inl l
  obtain ⟨j,hj,hp,eq⟩ := forward_edge he hl
  refine ⟨j,hj,hp,key_lt.mpr (.inr ⟨eq.symm,by rw [eq,hp]; exact (endpoint he).2⟩),
    Prod.Lex.le_iff.mpr ?_⟩
  change bearing j < bearing f ∨ bearing j=bearing f ∧ along (bearing j) j.1 ≤ along (bearing f) f.1
  rw [eq,hp]
  rcases key_lt.mp lt with l|⟨h,_⟩
  · exact .inl l
  exact .inr ⟨h,by rw [← h]; exact after_parallel he hf lt h⟩

def InOrder (l : List Arc) := l.Pairwise fun a b => key a < key b

theorem ordered_path (b : Balanced ts (rim S)) (hw : w.Perm (rim S)) (order : InOrder w)
    (s : List Arc) {l : List Arc} (he : w=s++e::l) : ∃ q, Route e.1 (e::l) q := by
  induction l generalizing s e with
  | nil => exact ⟨e.2,rfl,rfl⟩
  | cons f l ih =>
    obtain ⟨q,hq⟩ := ih (s++[e]) (e:=f) (by simpa using he)
    rw [he] at hw
    unfold InOrder at order
    rw [he,List.pairwise_append] at order
    have ho := List.pairwise_cons.mp order.2.1
    have lt := ho.1 f (by simp)
    obtain ⟨j,hj,hp,low,high⟩ := next_key b
      (hw.mem_iff.mp (by simp : e ∈ s++e::f::l)) (hw.mem_iff.mp (by simp : f ∈ s++e::f::l)) lt
    have eq : j=f := by
      rcases List.mem_append.mp (hw.mem_iff.mpr hj) with hm|hm
      · exact False.elim (low.not_ge (order.2.2 _ hm _ (List.mem_cons_self ..)).le)
      rcases List.mem_cons.mp hm with rfl|hm
      · exact False.elim (lt_irrefl _ low)
      rcases List.mem_cons.mp hm with e|hm
      · exact e
      exact False.elim ((List.pairwise_cons.mp ho.2).1 _ hm |>.not_ge <| high)
    rw [eq] at hp
    exact ⟨q,rfl,hp ▸ hq⟩

end GroemerDisks.Plane.Net
end

