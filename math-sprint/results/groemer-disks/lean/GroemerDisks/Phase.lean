module
public import GroemerDisks.Hex
public import GroemerDisks.Incidence
public import Mathlib.Algebra.Order.Floor.BigOperators

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Angles in the rounding procedure are measured in sixths of a turn.
A band is harmless at shift t when its endpoints round to the same integer. -/
structure Band where
  lo : ℝ
  hi : ℝ
  ord : lo ≤ hi

def Band.width (b : Band) := b.hi-b.lo
def Band.free (b : Band) (t : ℝ) := ⌊b.lo+t⌋ = ⌊b.hi+t⌋
def Band.hits (b : Band) (t : ℝ) := ⌊b.hi+t⌋-⌊b.lo+t⌋

def width (bs : List Band) := (bs.map Band.width).sum
def hits (bs : List Band) (t : ℝ) := (bs.map (fun b => b.hits t)).sum
def Free (bs : List Band) (t : ℝ) := ∀ b ∈ bs, Band.free b t

theorem hits_zero {bs : List Band} {t : ℝ} : 0 ≤ hits bs t ∧
    (hits bs t ≤ 0 → Free bs t) := by
  induction bs with
  | nil => simp [hits,Free]
  | cons b bs ih =>
    have hb : 0 ≤ b.hits t :=
      sub_nonneg.mpr (Int.floor_mono (add_le_add_left b.ord t))
    rw [show hits (b::bs) t=b.hits t+hits bs t by simp [hits]]
    refine ⟨add_nonneg hb ih.1, ?_⟩
    intro hn c hc
    rcases List.mem_cons.mp hc with rfl|h
    · unfold Band.free
      unfold Band.hits at *
      omega
    exact ih.2 (by linarith) c h

theorem grid_bound (bs : List Band) (n : ℕ) :
    ((∑ i ∈ Finset.range n, hits bs ((i:ℝ)/n) : ℤ) : ℝ) ≤ n * width bs + bs.length := by
  induction bs with
  | nil => simp [hits,width]
  | cons b bs ih =>
    have h (v : ℝ) : hits (b::bs) v = (⌊b.hi+v⌋-⌊b.lo+v⌋)+hits bs v :=
      by simp [hits,Band.hits]
    simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,Int.sum_floor_add_div,
      Int.cast_add,Int.cast_sub,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [show width (b::bs) = b.hi-b.lo+width bs by simp [width,Band.width]]
    linarith [Int.floor_le ((n:ℝ)*b.hi),Int.lt_floor_add_one ((n:ℝ)*b.lo)]

theorem grid_below (bs : List Band) (k : ℤ) (hw : width bs < k) :
    ∃ t : ℝ, hits bs t < k := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((bs.length:ℝ)/(k-width bs))
  rw [div_lt_iff₀ (by linarith : 0 < k-width bs)] at hn
  by_contra! he
  have h (i : ℕ) (_ : i ∈ Finset.range n) : k ≤ hits bs ((i:ℝ)/n) := he _
  have hl := Finset.sum_le_sum h
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hl
  have hz : (n:ℝ)*k ≤ ((∑ i ∈ Finset.range n, hits bs ((i:ℝ)/n) : ℤ) : ℝ) :=
    by exact_mod_cast hl
  linarith [grid_bound bs n]

theorem choose_shift (bs : List Band) (hw : width bs < 1) :
    ∃ t : ℝ, Free bs t := by
  obtain ⟨t,ht⟩ := grid_below bs 1 (by simpa using hw)
  exact ⟨t,hits_zero.2 (by omega)⟩

theorem no_width {bs : List Band} (h : width bs ≤ 0) (t : ℝ) : Free bs t := by
  have aux (l : List Band) : 0 ≤ width l := by
    induction l with
    | nil => simp [width]
    | cons b bs ih =>
      rw [show width (b::bs)=b.width+width bs by simp [width]]
      exact add_nonneg (sub_nonneg.mpr b.ord) ih
  induction bs with
  | nil => simp [Free]
  | cons b bs ih =>
    have he : b.width+width bs ≤ 0 := by simpa [width] using h
    have ho := b.ord
    unfold Band.width at he
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hm
    · have heq : c.lo=c.hi := by linarith [aux bs]
      simp [Band.free,heq]
    exact ih (by linarith) c hm

theorem width_append (a b : List Band) : width (a++b) = width a + width b := by
  simp [width]

theorem Free.append {a b : List Band} {t} (h : Free a t) (k : Free b t) :
    Free (a++b) t := by
  intro c hc
  exact (List.mem_append.mp hc).elim (h c) (k c)

theorem Free.shift {bs : List Band} {t : ℝ} (h : Free bs t) (z : ℤ) : Free bs (t-z) := by
  intro b hb
  unfold Band.free
  rw [← add_sub_assoc,← add_sub_assoc,Int.floor_sub_intCast,Int.floor_sub_intCast,h b hb]

theorem Band.free.eq {b : Band} {t u v : ℝ} (h : b.free t)
    (hu : b.lo ≤ u ∧ u ≤ b.hi) (hv : b.lo ≤ v ∧ v ≤ b.hi) :
    ⌊u+t⌋ = ⌊v+t⌋ := by
  have hm (x : ℝ) (hx : b.lo ≤ x ∧ x ≤ b.hi) : ⌊x+t⌋ = ⌊b.hi+t⌋ := by
    exact le_antisymm (Int.floor_mono (by linarith [hx.2]))
      (by rw [← h]; exact Int.floor_mono (by linarith [hx.1]))
  exact (hm _ hu).trans (hm _ hv).symm

def scale : ℝ := 3/π
theorem scale_pos : 0 < scale := div_pos (by norm_num) pi_pos
theorem scale_pi : scale * π = 3 := div_mul_cancel₀ _ pi_pos.ne'
theorem rate : 2*(2-√3)*scale = β := by unfold scale β; ring

structure Ray where
  h : ℝ
  len : ℝ

def index (t : ℝ) (r : Ray) := ⌊r.h+t⌋
def tally (t : ℝ) (w : List Ray) := trace (w.map (index t))
def border (w : List Ray) := (w.map Ray.len).sum

structure Tile where
  f : Face
  h : ℝ
  flip : Bool

namespace Tile
variable (a : Tile)

def u : ℝ := 1-scale*(if a.flip then a.f.y else a.f.z)
def v : ℝ := scale*(if a.flip then a.f.z else a.f.y)-1
def tab : Band :=
  ⟨a.h + min 0 (min a.u a.v), a.h + max 0 (max a.u a.v),
    by linarith [min_le_left (0:ℝ) (min a.u a.v),le_max_left (0:ℝ) (max a.u a.v)]⟩
def word : List Ray :=
  [⟨a.h,a.f.a⟩, ⟨a.h+a.u+2,if a.flip then a.f.c else a.f.b⟩,
    ⟨a.h+a.v+4,if a.flip then a.f.b else a.f.c⟩]

theorem spread : a.tab.width ≤ scale*a.f.dev := by
  have hx : a.f.x-π/3 ≤ a.f.dev := le_max_left _ _
  have hz : π/3-a.f.z ≤ a.f.dev := le_max_right _ _
  have he := mul_le_mul_of_nonneg_left hx scale_pos.le
  have ht := mul_le_mul_of_nonneg_left hz scale_pos.le
  have h1 := mul_le_mul_of_nonneg_left a.f.xy scale_pos.le
  have h2 := mul_le_mul_of_nonneg_left a.f.yz scale_pos.le
  have h3 := congrArg (scale * ·) a.f.sum
  have h4 := scale_pi
  have h5 : 0 ≤ scale*a.f.dev :=
    mul_nonneg scale_pos.le ((sub_nonneg.mpr a.f.xbig).trans hx)
  simp only [Band.width,tab,Tile.u,Tile.v]
  rw [sub_le_iff_le_add]
  simp only [add_min, add_max]
  cases a.flip <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    repeat' first | apply max_le | apply le_min | linarith

theorem equi_zero (he : a.f.Equi) : a.tab.width = 0 := by
  have h := a.spread
  rw [Face.dev,he.1,he.2.2.1,sub_self,max_self,mul_zero] at h
  exact le_antisymm h (sub_nonneg.mpr a.tab.ord)

theorem right_tab (he : a.f.RightIso) :
    a.tab.lo = a.h-1/4 ∧ a.tab.hi = a.h+1/4 := by
  have hu : a.u = 1/4 := by
    unfold u
    rw [he.2.1,he.2.2.1,ite_self]
    linarith [scale_pi]
  have hv : a.v = -1/4 := by
    unfold v
    rw [he.2.1,he.2.2.1,ite_self]
    linarith [scale_pi]
  norm_num [tab,hu,hv]
  ring

theorem unit_loop {t} (h : a.tab.free t) : tally t a.word = loop 1 := by
  have hh : a.tab.lo ≤ a.h ∧ a.h ≤ a.tab.hi := by
    simp [tab]
  have hu : a.tab.lo ≤ a.h+a.u ∧ a.h+a.u ≤ a.tab.hi := by
    simp [tab]
  have hv : a.tab.lo ≤ a.h+a.v ∧ a.h+a.v ≤ a.tab.hi := by
    simp [tab]
  have hu' : ⌊a.h+a.u+2+t⌋=⌊a.h+t⌋+2 := by
    rw [show a.h+a.u+2+t=a.h+a.u+t+2 by ring, Int.floor_add_ofNat, h.eq hu hh]
  have hv' : ⌊a.h+a.v+4+t⌋=⌊a.h+t⌋+4 := by
    rw [show a.h+a.v+4+t=a.h+a.v+t+4 by ring, Int.floor_add_ofNat, h.eq hv hh]
  have he (i : ℤ) : merge (dir i) (loop 0) = dir i := by simp [merge,loop]
  simp only [tally,word,index,List.map_cons,List.map_nil,trace,he,hu',hv']
  exact (dir_corners _).2
end Tile

def tabs (fs : List Tile) := fs.map Tile.tab
def faces (fs : List Tile) := fs.map Tile.f

theorem all_spread (fs : List Tile) :
    width (tabs fs) ≤ scale*errSum (faces fs) := by
  induction fs with
  | nil => simp [tabs,faces,width,errSum]
  | cons a fs ih =>
    simp only [tabs,faces,width,errSum,List.map_cons,List.sum_cons] at ih ⊢
    linarith [a.spread]

end GroemerDisks
end

