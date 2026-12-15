module
public import GroemerDisks.Paving

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! A lifted outline begins at the first heading and ends one turn later.
A negative turn costs its absolute size. -/

def turnsFrom (x : ℝ) : List ℝ → List ℝ
  | [] => []
  | y::l => (y-x)::turnsFrom y l

def declines (x : ℝ) : List ℝ → List Band
  | [] => []
  | y::l => ⟨y,max x y, le_max_right _ _⟩::declines y l

def debt (l : List ℝ) := (l.map (fun x => max 0 (-x))).sum

theorem declines_width (x : ℝ) (l : List ℝ) :
    width (declines x l) = debt (turnsFrom x l) := by
  induction l generalizing x with
  | nil => simp [declines,turnsFrom,debt,width]
  | cons y l ih =>
    have he : max x y-y = max 0 (-(y-x)) := by
      rcases le_total x y with h|h
      · rw [max_eq_right h,max_eq_left (by linarith)]; ring
      rw [max_eq_left h,max_eq_right (by linarith)]; ring
    simp only [declines,width,turnsFrom,debt,Band.width,List.map_cons,List.sum_cons,he] at ih ⊢
    rw [ih]

theorem declines_sorted {x t : ℝ} {l : List ℝ} (h : Free (declines x l) t) :
    ((x::l).map (fun y => ⌊y+t⌋)).Pairwise (· ≤ ·) := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    have hx : ⌊x+t⌋ ≤ ⌊y+t⌋ := by
      have hb : ⌊y+t⌋ = ⌊max x y+t⌋ :=
        h ⟨y,max x y,le_max_right _ _⟩ (List.mem_cons_self ..)
      rw [hb]
      exact Int.floor_mono (by linarith [le_max_left x y])
    have hy := ih (x:=y) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,hy⟩
    intro i hi
    rw [List.map_cons] at hi hy
    rcases List.mem_cons.mp hi with rfl|hm
    · exact hx
    exact hx.trans ((List.pairwise_cons.mp hy).1 i hm)

def chain (r : Ray) (w : List Ray) := w.map Ray.h ++ [r.h+6]
def exterior (r : Ray) (w : List Ray) := turnsFrom r.h (chain r w)
def avoid (fs : List Tile) (r : Ray) (w : List Ray) :=
  tabs fs ++ declines r.h (chain r w)

theorem rounded_form {fs : List Tile} {r : Ray} {w : List Ray}
    (p : Paved fs (r::w)) {t : ℝ} (h : Free (avoid fs r w) t) :
    ∃ x y z : ℤ, ((r::w).length:ℤ)^2-6*fs.length=form x y z := by
  let s := t - (⌊r.h+t⌋ : ℝ)
  have hs : Free (avoid fs r w) s := h.shift _
  have h0 : ⌊r.h+s⌋=0 := by
    unfold s
    rw [← add_sub_assoc,Int.floor_sub_intCast,sub_self]
  have h6 : ⌊r.h+6+s⌋=6 := by
    rw [show r.h+6+s=r.h+s+6 by ring,Int.floor_add_ofNat,h0,zero_add]
  have hl := declines_sorted (x:=r.h) (l:=chain r w) (t:=s)
    (fun b hb => hs b (List.mem_append_right _ hb))
  have hw : (r.h::chain r w).map (fun y => ⌊y+s⌋) =
      0::(w.map (index s) ++ [6]) := by
    simp only [chain,List.map_append,List.map_cons,List.map_nil,List.map_map,
      Function.comp_def,h0,h6]
    rfl
  rw [hw,List.pairwise_cons] at hl
  have ht := p.area (t:=s) (fun b hb => hs b (List.mem_append_left _ hb))
  unfold tally at ht
  let u := (r::w).map (index s)
  have hu : u=0::w.map (index s) := by simp [u,index,h0]
  have hg := List.pairwise_append.mp hl.2
  have h1 : u.Pairwise (· ≤ ·) := by
    rw [hu,List.pairwise_cons]
    exact ⟨fun i hi => hl.1 i (List.mem_append_left _ hi),hg.1⟩
  have h2 : ∀ i ∈ u, 0 ≤ i ∧ i ≤ 6 := by
    rw [hu]
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hm
    · decide
    exact ⟨hl.1 i (List.mem_append_left _ hm), hg.2.2 i hm 6 (by simp)⟩
  simpa only [u,List.length_map] using trace_form h1 h2 ht

theorem round_small {fs : List Tile} {r : Ray} {w : List Ray}
    (p : Paved fs (r::w))
    (hs : scale*errSum (faces fs)+debt (exterior r w)<1) :
    ∃ x y z : ℤ, ((r::w).length:ℤ)^2-6*fs.length=form x y z := by
  have h : width (avoid fs r w)<1 := by
    rw [avoid,width_append,declines_width]
    exact lt_of_le_of_lt (add_le_add_left (all_spread fs) _) hs
  obtain ⟨t,ht⟩ := choose_shift _ h
  exact rounded_form p ht

/-- At total error one the crude union bound permits a full covering.
Equilateral and right faces, with length-two boundary, force even multiplicity. -/
theorem round_limit {fs : List Tile} {r : Ray} {w : List Ray}
    (p : Paved fs (r::w)) (hs : scale*errSum (faces fs) ≤ 1)
    (hg : debt (exterior r w) ≤ 0)
    (hb : border (r::w) ≤ 2*((r::w).length:ℝ))
    (he : ∀ a ∈ fs, a.f.Equi ∨ a.f.RightIso) :
    ∃ x y z : ℤ, ((r::w).length:ℤ)^2-6*fs.length=form x y z := by
  obtain ⟨t,ht⟩ := grid_below (tabs fs) 2 (by
    push_cast
    linarith [all_spread fs])
  have hm : marks t (r::w)=0 := by
    have hl := (border_min p.lengths).2 hb
    unfold marks
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    simp [markLong,hl i hi]
  have h := p.parity t he
  rw [hm] at h
  have hf : Free (tabs fs) t := hits_zero.2 (by omega)
  exact rounded_form p (hf.append (no_width (by rw [declines_width]; exact hg) t))

end GroemerDisks
end

