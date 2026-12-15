module
public import GroemerDisks.Phase

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

def Ray.back (r : Ray) : Ray := ⟨r.h+3,r.len⟩
def Ray.lift (r : Ray) (k : ℤ) : Ray := ⟨r.h+6*k,r.len⟩

/-- Construct the exterior word from triangular faces and bridge traversals.
A complete turn may be added to any heading, by cycling the word. -/
inductive Paved : List Tile → List Ray → Prop
  | empty : Paved [] []
  | pair (a : Ray) (h : 2 ≤ a.len) : Paved [] [a,a.back]
  | cell (f : Tile) : Paved [f] f.word
  | join {fs gs u v} : Paved fs u → Paved gs v → Paved (fs++gs) (u++v)
  | cycle {fs u v} : Paved fs (u++v) → Paved fs (v++u)
  | erase {fs w a} : Paved fs (a::a.back::w) → Paved fs w
  | lift {fs w a} (k : ℤ) : Paved fs (a::w) → Paved fs (a.lift k::w)
  | order {fs gs w} : Paved fs w → fs.Perm gs → Paved gs w

theorem Paved.lengths {fs w} (p : Paved fs w) :
    ∀ a ∈ w, 2 ≤ a.len := by
  induction p with
  | empty => simp
  | pair a h => simp [Ray.back,h]
  | cell f =>
    cases hh : f.flip <;> simp [Tile.word,hh,f.f.a2,f.f.b2,f.f.c2]
  | join _ _ ih jh =>
    intro a ha
    exact (List.mem_append.mp ha).elim (ih a) (jh a)
  | cycle _ ih =>
    intro a ha
    exact ih a (List.mem_append.mpr (List.mem_append.mp ha).symm)
  | erase _ ih => exact fun a ha => ih a (by simp [ha])
  | @lift fs w a k _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact ih a (List.mem_cons_self ..)
    exact ih a (List.mem_cons_of_mem _ h)
  | order _ _ ih => exact ih

theorem border_min {w : List Ray} (h : ∀ a ∈ w, 2 ≤ a.len) :
    2*(w.length:ℝ) ≤ border w ∧ (border w ≤ 2*(w.length:ℝ) → ∀ a ∈ w, a.len=2) := by
  induction w with
  | nil => simp [border]
  | cons a w ih =>
    have ha := h a (List.mem_cons_self ..)
    have hw := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [show border (a::w) = a.len+border w by simp [border],
      List.length_cons,Nat.cast_add,Nat.cast_one]
    refine ⟨by linarith [hw.1],?_⟩
    intro hs b hb
    rcases List.mem_cons.mp hb with rfl|h'
    · linarith [hw.1]
    exact hw.2 (by linarith) b h'

theorem index_back (a : Ray) (t : ℝ) : index t a.back = index t a+3 := by
  simp only [index,Ray.back]
  rw [show a.h+3+t=a.h+t+3 by ring,Int.floor_add_ofNat]

theorem index_lift (a : Ray) (t : ℝ) (k : ℤ) :
    index t (a.lift k) = index t a+6*k := by
  simp only [index,Ray.lift]
  rw [show a.h+6*k+t=a.h+t+↑(6*k:ℤ) by push_cast; ring,Int.floor_add_intCast]

theorem Paved.area {fs w} (p : Paved fs w) {t} (hf : Free (tabs fs) t) :
    tally t w = loop fs.length := by
  induction p with
  | empty => simp [tally,trace]
  | pair a h =>
    have he (i : ℤ) : merge (dir i) (loop 0) = dir i := by simp [merge,loop]
    simp only [tally,List.map_cons,List.map_nil,trace,index_back,he,List.length_nil,Nat.cast_zero]
    exact (dir_corners _).1
  | cell f =>
    simpa using f.unit_loop (t:=t) (hf f.tab (by simp [tabs]))
  | @join fs gs u v _ _ ih jh =>
    have hu := ih (fun b hb => hf b (by simp only [tabs,List.map_append]; exact List.mem_append_left _ hb))
    have hv := jh (fun b hb => hf b (by simp only [tabs,List.map_append]; exact List.mem_append_right _ hb))
    simp only [tally,List.map_append,trace_append,List.length_append,Nat.cast_add] at *
    simp [hu,hv,merge,loop]
  | cycle _ ih =>
    specialize ih hf
    simp only [tally,List.map_append,trace_append] at ih ⊢
    exact loop_rotate ih
  | @erase fs w a _ ih =>
    specialize ih hf
    simp only [tally,List.map_cons,trace,index_back,← merge_assoc,(dir_corners _).1] at ih
    rw [show ∀ w, merge (loop 0) w=w by intro u; simp [merge,loop]] at ih
    exact ih
  | @lift fs w a k _ ih =>
    have hd : dir (index t (a.lift k))=dir (index t a) := by
      apply dir_congr
      rw [index_lift]
      omega
    specialize ih hf
    simp only [tally,List.map_cons,trace,hd] at ih ⊢
    exact ih
  | order _ perm ih =>
    rw [← perm.length_eq]
    exact ih (fun b hb => hf b ((perm.map Tile.tab).mem_iff.mp hb))

/-- Count phase cuts on non-unit edges. Backtracking contributes an even number. -/
def markLong (t : ℝ) (r : Ray) : ℤ :=
  if 2 < r.len then ⌊r.h+1/4+t⌋ - ⌊r.h-1/4+t⌋ else 0

def marks (t : ℝ) (w : List Ray) := (w.map (markLong t)).sum

theorem mark_shift (t : ℝ) (r : Ray) (i : ℤ) :
    markLong t ⟨r.h+i,r.len⟩=markLong t r := by
  unfold markLong
  rw [show r.h+i+1/4+t=r.h+1/4+t+i by ring,
      show r.h+i-1/4+t=r.h-1/4+t+i by ring,
      Int.floor_add_intCast,Int.floor_add_intCast]
  split <;> omega

theorem Tile.marked {f : Tile} (t : ℝ) (he : f.f.Equi ∨ f.f.RightIso) :
    marks t f.word = f.tab.hits t := by
  rcases he with he|he
  · have h : f.tab.hi=f.tab.lo := sub_eq_zero.mp (f.equi_zero he)
    simp [marks,Tile.word,markLong,Band.hits,h,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2]
  · have ha : 2 < f.f.a := by nlinarith [he.2.2.2.1,f.f.a2]
    obtain ⟨hl,hu⟩ := f.right_tab he
    simp [marks,Tile.word,markLong,Band.hits,hu,hl,ha,he.2.2.2.2.1,he.2.2.2.2.2]

theorem Paved.parity {fs w} (p : Paved fs w) (t : ℝ)
    (he : ∀ a ∈ fs, a.f.Equi ∨ a.f.RightIso) :
    marks t w % 2 = hits (tabs fs) t % 2 := by
  induction p with
  | empty => simp [marks,hits,tabs]
  | pair a h =>
    have ha : markLong t a.back = markLong t a := by
      simpa [Ray.back] using mark_shift t a 3
    simp [marks,ha,hits,tabs]
    omega
  | cell f =>
    rw [Tile.marked t (he f (by simp))]
    simp [hits,tabs]
  | join _ _ ih jh =>
    specialize ih (fun a ha => he a (List.mem_append_left _ ha))
    specialize jh (fun a ha => he a (List.mem_append_right _ ha))
    simp only [marks,hits,tabs,List.map_append,List.sum_append] at *
    omega
  | cycle _ ih =>
    simpa [marks,add_comm] using ih he
  | @erase fs w a _ ih =>
    have ha : markLong t a.back = markLong t a := by
      simpa [Ray.back] using mark_shift t a 3
    specialize ih he
    simp only [marks,List.map_cons,List.sum_cons,ha] at ih ⊢
    omega
  | @lift fs w a k _ ih =>
    have ha : markLong t (a.lift k) = markLong t a := by
      simpa [Ray.lift] using mark_shift t a (6*k)
    simpa [marks,ha] using ih he
  | order _ perm ih =>
    simp only [hits,tabs,← ((perm.map Tile.tab).map (fun b => b.hits t)).sum_eq]
    exact ih (fun a ha => he a (perm.mem_iff.mp ha))

end GroemerDisks
end

