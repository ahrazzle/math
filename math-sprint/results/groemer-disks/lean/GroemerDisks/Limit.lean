module
public import GroemerDisks.Routes

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! A tie in the area estimate leaves only equilateral triangles and
halves of squares. Round the legs of each square and use the corresponding
diagonal of the resulting rhombus, regardless of the number of squares. -/

def diag (i j : ℤ) : Walk :=
  ⟨-(dir i).x-(dir j).x,-(dir i).y-(dir j).y,0⟩

theorem diag_loop (i j : ℤ) (h : j=i+1 ∨ j=i+2) :
    merge (diag i j) (merge (dir i) (dir j)) = loop 1 := by
  have hi : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 := by omega
  unfold diag
  rcases h with rfl|rfl
  · rw [dir_congr (show i%6=(i%6)%6 by omega),
        dir_congr (show (i+1)%6=(i%6+1)%6 by omega)]
    rcases hi with h|h|h|h|h|h <;> rw [h] <;> decide
  rw [dir_congr (show i%6=(i%6)%6 by omega),
      dir_congr (show (i+2)%6=(i%6+2)%6 by omega)]
  rcases hi with h|h|h|h|h|h <;> rw [h] <;> decide

theorem diag_reverse (i j : ℤ) :
    merge (diag i j) (diag (i+3) (j+3))=loop 0 := by
  have hi := (dir_corners i).1
  have hj := (dir_corners j).1
  simp only [merge,loop,Walk.mk.injEq,diag] at hi hj ⊢
  obtain ⟨hi,hu,_⟩ := hi
  obtain ⟨hj,hv,_⟩ := hj
  rw [show (dir (i+3)).x= -(dir i).x by omega,show (dir (i+3)).y= -(dir i).y by omega,
      show (dir (j+3)).x= -(dir j).x by omega,show (dir (j+3)).y= -(dir j).y by omega]
  constructor
  · ring
  constructor <;> ring

def mapped (t : ℝ) (r : Ray) : Walk :=
  if 2 < r.len then diag ⌊r.h+9/4+t⌋ ⌊r.h+15/4+t⌋ else dir (index t r)

theorem mapped_back (t : ℝ) (r : Ray) :
    merge (mapped t r) (mapped t r.back) = loop 0 := by
  unfold mapped
  by_cases h : 2 < r.len
  · rw [ite_eq_left h,ite_eq_left (show 2 < r.back.len from h)]
    simp only [Ray.back]
    rw [show r.h+3+9/4+t=r.h+9/4+t+3 by ring,
        show r.h+3+15/4+t=r.h+15/4+t+3 by ring,Int.floor_add_ofNat,Int.floor_add_ofNat]
    exact diag_reverse _ _
  rw [ite_eq_right h,ite_eq_right (show ¬2 < r.back.len from h),index_back]
  exact (dir_corners _).1

theorem mapped_lift (t : ℝ) (r : Ray) (k : ℤ) : mapped t (r.lift k)=mapped t r := by
  unfold mapped
  by_cases h : 2 < r.len
  · rw [ite_eq_left h,ite_eq_left (show 2 < (r.lift k).len from h)]
    simp only [Ray.lift]
    rw [show r.h+6*k+9/4+t=r.h+9/4+t+↑(6*k:ℤ) by push_cast; ring,
        show r.h+6*k+15/4+t=r.h+15/4+t+↑(6*k:ℤ) by push_cast; ring,
        Int.floor_add_intCast,Int.floor_add_intCast,diag,diag]
    rw [dir_congr (show (⌊r.h+9/4+t⌋+6*k)%6=⌊r.h+9/4+t⌋%6 by omega),
        dir_congr (show (⌊r.h+15/4+t⌋+6*k)%6=⌊r.h+15/4+t⌋%6 by omega)]
  rw [ite_eq_right h,ite_eq_right (show ¬2 < (r.lift k).len from h),index_lift]
  apply dir_congr
  omega

def walkMap (t : ℝ) : List Ray → Walk
  | [] => loop 0
  | r::l => merge (mapped t r) (walkMap t l)

theorem map_join (t : ℝ) (u v : List Ray) :
    walkMap t (u++v) = merge (walkMap t u) (walkMap t v) := by
  induction u with
  | nil => simp [walkMap,loop,merge]
  | cons a l ih => simp only [List.cons_append,walkMap,ih,merge_assoc]

theorem map_short (t : ℝ) {w : List Ray} (h : ∀ r ∈ w, r.len=2) :
    walkMap t w=tally t w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    specialize ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    simp [walkMap,ih,mapped,h a (List.mem_cons_self ..),tally,trace]

theorem Tile.map_loop (a : Tile) (t : ℝ) (h : a.f.Equi ∨ a.f.RightIso) :
    walkMap t a.word = loop 1 := by
  rcases h with h|h
  · rw [map_short t (by simp [word,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2])]
    apply a.unit_loop
    rw [Band.free,sub_eq_zero.mp (a.equi_zero h)]
  have hu : a.u = 1/4 := by
    unfold u
    rw [h.2.1,h.2.2.1,ite_self]
    linarith [scale_pi]
  have hv : a.v = -1/4 := by
    unfold v
    rw [h.2.1,h.2.2.1,ite_self]
    linarith [scale_pi]
  have hl : 2 < a.f.a := by nlinarith [h.2.2.2.1,a.f.a2]
  have hi : ∀ w, merge w (loop 0)=w := by intro w; simp [merge,loop]
  simp only [word,walkMap,hi,mapped,hl,↓reduceIte,h.2.2.2.2.1,h.2.2.2.2.2,ite_self,
    lt_self_iff_false,index,hu,hv,show a.h+1/4+2=a.h+9/4 by ring,
    show a.h+ -1/4+4=a.h+15/4 by ring]
  apply diag_loop
  have h1 : (⌊a.h+9/4+t⌋:ℝ) < ⌊a.h+15/4+t⌋ := by
    linarith [Int.floor_le (a.h+9/4+t),Int.lt_floor_add_one (a.h+15/4+t)]
  have h2 : (⌊a.h+15/4+t⌋:ℝ) < ⌊a.h+9/4+t⌋+3 := by
    linarith [Int.floor_le (a.h+15/4+t),Int.lt_floor_add_one (a.h+9/4+t)]
  have hi1 : ⌊a.h+9/4+t⌋ < ⌊a.h+15/4+t⌋ := by exact_mod_cast h1
  have hi2 : ⌊a.h+15/4+t⌋ < ⌊a.h+9/4+t⌋+3 := by exact_mod_cast h2
  omega

theorem Paved.map_area {fs w} (p : Paved fs w) (t : ℝ)
    (he : ∀ a ∈ fs, a.f.Equi ∨ a.f.RightIso) : walkMap t w=loop fs.length := by
  induction p with
  | empty => simp [walkMap]
  | pair a h =>
    have hi : ∀ w, merge w (loop 0)=w := by intro w; simp [merge,loop]
    simp only [walkMap,hi,mapped_back,List.length_nil,Nat.cast_zero]
  | cell f => simpa using f.map_loop t (he f (by simp))
  | join _ _ ih jh =>
    specialize ih (fun a ha => he a (List.mem_append_left _ ha))
    specialize jh (fun a ha => he a (List.mem_append_right _ ha))
    rw [map_join,ih,jh]
    simp [loop,merge]
  | cycle _ ih =>
    specialize ih he
    rw [map_join] at ih ⊢
    exact loop_rotate ih
  | erase _ ih =>
    specialize ih he
    rw [walkMap,walkMap,← merge_assoc,mapped_back] at ih
    rw [show ∀ w, merge (loop 0) w=w by intro u; simp [merge,loop]] at ih
    exact ih
  | lift _ _ ih =>
    rw [walkMap,mapped_lift]
    exact ih he
  | order _ perm ih =>
    rw [← perm.length_eq]
    exact ih (fun a ha => he a (perm.mem_iff.mp ha))

theorem mosaic_form {fs : List Tile} {r : Ray} {w : List Ray}
    (p : Paved fs (r::w)) (hg : debt (exterior r w) ≤ 0)
    (hb : border (r::w) ≤ 2*((r::w).length:ℝ))
    (he : ∀ a ∈ fs, a.f.Equi ∨ a.f.RightIso) :
    ∃ x y z : ℤ, ((r::w).length:ℤ)^2-6*fs.length=form x y z := by
  let s := -r.h
  have h0 : ⌊r.h+s⌋=0 := by simp [s]
  have hs : Free (declines r.h (chain r w)) s :=
    no_width (by rw [declines_width]; exact hg) s
  have h6 : ⌊r.h+6+s⌋=6 := by
    rw [show r.h+6+s=r.h+s+6 by ring,Int.floor_add_ofNat,h0,zero_add]
  have hl := declines_sorted (x:=r.h) (l:=chain r w) (t:=s)
    hs
  have hw : (r.h::chain r w).map (fun y => ⌊y+s⌋) =
      0::(w.map (index s) ++ [6]) := by
    simp only [chain,List.map_append,List.map_cons,List.map_nil,List.map_map,
      Function.comp_def,h0,h6]
    rfl
  rw [hw,List.pairwise_cons] at hl
  have ht := p.map_area s he
  rw [map_short s ((border_min p.lengths).2 hb)] at ht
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


namespace Mesh
variable {n : ℕ} (m : Mesh n)

theorem tie_repr (h : m.A+m.P ≤ candidate n m.b + 2*alpha*m.error) :
    12*n ≤ cap m.b ∧ ¬Exceptional n m.b := by
  obtain ⟨hr,hb,hs⟩ := m.basic.2 h
  have hg : debt (exterior m.first m.rest) ≤ 0 := by
    have ha := m.cuts.account.1
    rw [hr] at ha
    simp only [areaSum,stretchSum,List.map_nil,List.sum_nil,sub_zero] at ha
    apply nonpos_of_mul_nonpos_right ha
    linarith [rt3_bounds.2]
  exact repr_bound m.euler (mosaic_form m.paved hg hb.le
    (fun a ha => hs a.f (List.mem_map_of_mem ha)))

/-- The stronger star cost is needed in just one exceptional case. -/
def StrictStar : Prop := Exceptional n (threshold n) → m.r=1 → m.b+1=threshold n →
    candidate n m.b+3*alpha < m.A+m.P

theorem closed_steps (hn : 2 ≤ n) (h : m.excess ≤ alpha) (hs : m.StrictStar) :
    (m.b=bestSteps n ∧ m.error ≤ 1/2) ∨ (m.excess=alpha ∧ m.Sharp (bestSteps n+1)) := by
  have hl := (threshold_bounds hn).1
  have hk : threshold n ≤ m.b+m.r := floor_bound hl (isoperimetric (peel_bounds m.peels).1)
  have hu : m.A+m.P ≤ candidate n (bestSteps n+1) := by
    unfold excess at h
    simp only [candidate,Nat.cast_add,Nat.cast_one] at h ⊢
    linarith
  have hd : (m.b:ℝ)+2*m.error ≤ (bestSteps n:ℝ)+1 := by
    apply le_of_mul_le_mul_left _ alpha_pos
    have hi := m.basic.1
    simp only [candidate,Nat.cast_add,Nat.cast_one] at hi hu
    linarith
  have hr := m.error_lower
  have hi : m.b+2*m.r ≤ bestSteps n+1 := by
    have hh : (m.b:ℝ)+2*(m.r:ℝ) ≤ (bestSteps n:ℝ)+1 := by linarith
    exact_mod_cast hh
  have hb : bestSteps n ≤ m.b := by
    by_cases he : Exceptional n (threshold n)
    · have hq : bestSteps n = threshold n+1 := by rw [bestSteps,ite_eq_left he]
      by_contra! hlow
      have hn1 : m.b+1 ≠ threshold n := by
        intro h1
        have ht := hs he (by omega) h1
        rw [show bestSteps n+1=m.b+3 by omega] at hu
        simp only [candidate,Nat.cast_add,Nat.cast_ofNat] at ht hu
        linarith
      have hf : 12*n ≤ cap m.b ∧ ¬Exceptional n m.b := by
        rcases lt_or_ge m.error 1 with hsmall|hbig
        · exact repr_bound m.euler (round_small m.paved hsmall)
        apply m.tie_repr
        apply hu.trans
        have hd' : (bestSteps n:ℝ)+1 ≤ m.b+2*m.error := by
          by_cases h2 : m.b=threshold n
          · rw [h2,hq,Nat.cast_add,Nat.cast_one]; linarith
          have h3 : m.b+2*m.r=bestSteps n+1 := by omega
          have h4 : (m.b:ℝ)+2*m.r=(bestSteps n:ℝ)+1 := by exact_mod_cast h3
          linarith
        simp only [candidate,Nat.cast_add,Nat.cast_one]
        linarith [mul_le_mul_of_nonneg_left hd' alpha_pos.le]
      have hb := floor_bound hl hf.1
      exact hf.2 ((show threshold n=m.b by omega) ▸ he)
    rw [bestSteps,ite_eq_right he]
    exact (m.close_round _ hl (by rwa [bestSteps,ite_eq_right he] at hu)).1
  by_cases ht : m.b=bestSteps n
  · exact Or.inl ⟨ht,by rw [ht] at hd; linarith⟩
  have hb' : bestSteps n+1 ≤ m.b := by omega
  have heq := hu.antisymm (m.value_iff _ hb').1
  refine Or.inr ⟨?_,(m.value_iff _ hb').2.mp heq⟩
  rw [excess,heq]
  simp only [candidate,Nat.cast_add,Nat.cast_one]
  ring

end Mesh

/-- A nonobtuse triangle with a long side has area at least two. -/
theorem Face.long_area (f : Face) (h : f.x ≤ π/2) (hl : 2*√2 ≤ f.a) :
    2 ≤ f.area := by
  have ha : 8 ≤ f.a^2 := by nlinarith [rt2_sq,rt2_bounds.1]
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [pi_pos,f.xpos] : -(π/2) ≤ f.x) h
  have hs : √3/2 ≤ sin f.x := by
    rw [← sin_pi_div_three]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h f.xbig
  have hm : 4 ≤ f.b*f.c := by nlinarith [f.b2,f.c2]
  unfold Face.area
  by_cases hh : 5 ≤ f.b*f.c
  · linarith [mul_le_mul_of_nonneg_right hh f.sx.le,rt3_bounds.1]
  have hx : 0 ≤ f.b*f.c*cos f.x := mul_nonneg (by linarith) hc
  have hy : f.b*f.c*cos f.x ≤ 8 := by
    linarith [mul_le_mul_of_nonneg_left (cos_le_one f.x) (by linarith : 0 ≤ f.b*f.c)]
  have hz := mul_nonneg (show 0 ≤ f.b^2-4 by nlinarith [f.b2])
    (show 0 ≤ f.c^2-4 by nlinarith [f.c2])
  have hw : 16 ≤ (f.b*f.c*sin f.x)^2 := by
    have ht := congrArg (fun u => u*(f.b*f.c)^2) (sin_sq_add_cos_sq f.x)
    linarith [ht,hz,f.coslaw,mul_nonneg hx (sub_nonneg.mpr hy)]
  nlinarith [mul_nonneg (show 0 ≤ f.b*f.c by linarith) f.sx.le]

def flag (l : ℝ) : ℕ := if 2*√2 ≤ l then 1 else 0
def flagged (w : List Ray) : ℕ := (w.map fun r => flag r.len).sum
def flags (fs : List Tile) : ℕ := (fs.map fun a => flagged a.word).sum

theorem Tile.flag_total (a : Tile) :
    flagged a.word = flag a.f.a + flag a.f.b + flag a.f.c := by
  cases hh : a.flip <;> simp [flagged,Tile.word,hh] <;> omega

theorem Tile.flag_cost (a : Tile) (hh : a.f.x ≤ π/2) :
    (flagged a.word:ℝ) ≤ 6*(a.f.area-√3) := by
  rw [a.flag_total]
  have hv := a.f.shape_cost hh
  by_cases hb : 2*√2 ≤ a.f.b
  · have hl : (0.8:ℝ) ≤ a.f.extra := by
      unfold Face.extra
      linarith [rt2_bounds.1,a.f.c2]
    have hf (l : ℝ) : (flag l:ℝ) ≤ 1 := by unfold flag; split <;> norm_num
    rw [Nat.cast_add,Nat.cast_add]
    linarith [hf a.f.a,hf a.f.b,hf a.f.c,hv.2.2.2,(a.f.shape_bounds hh).2.2.2]
  have hc : ¬2*√2 ≤ a.f.c := fun h => hb (h.trans a.f.cb)
  simp only [flag,ite_eq_right hb,ite_eq_right hc,add_zero]
  split
  · rename_i ha
    rw [Nat.cast_one]
    linarith [a.f.long_area hh ha,rt3_bounds.2]
  rw [Nat.cast_zero]
  linarith [hv.2.1,hv.1]

theorem Paved.flag_parity {fs w} (p : Paved fs w) :
    flags fs % 2 = flagged w % 2 := by
  induction p with
  | empty => simp [flags,flagged]
  | pair a h => simp [flags,flagged,Ray.back]; omega
  | cell a => simp [flags]
  | join _ _ ih jh =>
    simp only [flags,flagged,List.map_append,List.sum_append] at *
    omega
  | cycle _ ih => simpa [flagged,add_comm] using ih
  | erase _ ih =>
    simp only [flagged,List.map_cons,List.sum_cons,Ray.back] at ih ⊢
    omega
  | lift _ _ ih => simpa [flagged,Ray.lift] using ih
  | order _ perm ih =>
    simp only [flags,← (perm.map (fun a => flagged a.word)).sum_eq]
    exact ih

theorem flags_cost (fs : List Tile) (h : ∀ f ∈ faces fs, f.x ≤ π/2) :
    (flags fs:ℝ) ≤ 6*spent (faces fs) := by
  induction fs with
  | nil => simp [flags,spent,faces,areaSum]
  | cons a fs ih =>
    specialize ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have ha := a.flag_cost (h a.f (List.mem_cons_self ..))
    simp only [flags,spent,faces,List.map_cons,List.sum_cons,Nat.cast_add,areaSum,
      List.length_cons,Nat.cast_one] at ih ⊢
    linarith

theorem flags_zero {fs : List Tile} (h : flags fs=0) :
    ∀ a ∈ fs, a.f.a < 2*√2 := by
  intro a ha
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  simp only [flags,List.map_append,List.map_cons,List.sum_append,List.sum_cons,a.flag_total] at h
  have hf : flag a.f.a = 0 := by omega
  unfold flag at hf
  split at hf
  · contradiction
  exact lt_of_not_ge (by assumption)

theorem short_border {w : List Ray} (h : ∀ a ∈ w, 2 ≤ a.len)
    (he : border w ≤ 2*(w.length:ℝ) + alpha) : ∀ a ∈ w, a.len < 2*√2 := by
  intro a ha
  obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
  have hl := (border_min (w:=u) (fun b hb => h b (List.mem_append_left _ hb))).1
  have hr := (border_min (w:=v) (fun b hb =>
    h b (List.mem_append_right _ (List.mem_cons_of_mem _ hb)))).1
  simp only [alpha,border,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
    List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one] at hl hr he
  linarith [rt2_bounds.1,rt3_bounds.1]

theorem nonobtuse {fs : List Face} (h : scale*errSum fs ≤ 1/2) :
    ∀ f ∈ fs, f.x ≤ π/2 := by
  intro f hf
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hf
  rw [show errSum (u++f::v)=errSum u+(f.dev+errSum v) by simp [errSum]] at h
  have he : f.x-π/3 ≤ f.dev := le_max_left _ _
  apply le_of_mul_le_mul_left _ scale_pos
  linarith [scale_pi,mul_le_mul_of_nonneg_left he scale_pos.le,
    mul_nonneg scale_pos.le (err_nonneg u),mul_nonneg scale_pos.le (err_nonneg v)]

namespace Mesh
variable {n : ℕ} (m : Mesh n)

theorem retained_short (he : m.excess ≤ alpha)
    (hb : m.b=bestSteps n) (hs : m.error ≤ 1/2) :
    (∀ r ∈ m.first::m.rest, r.len < 2*√2) ∧
    (∀ f ∈ faces m.tiles, f.a < 2*√2) := by
  have ha : scale*errSum (faces m.tiles) ≤ 1/2 := by
    unfold error at hs
    linarith [debt_nonneg (exterior m.first m.rest)]
  have hi := flags_cost _ (nonobtuse ha)
  have heul : ((faces m.tiles).length:ℝ)+m.b+2=2*(n:ℝ) := by
    simp only [faces,List.length_map,Mesh.b]
    exact_mod_cast m.euler
  have hp : 2*(m.b:ℝ) ≤ m.outline := (border_min m.paved.lengths).1
  have ht : spent (faces m.tiles) + (m.outline - 2*(m.b:ℝ)) ≤ alpha := by
    have g := m.cuts.account.1
    have z := mul_nonneg (show 0 ≤ 2*(2-√3) by linarith [rt3_bounds.2])
      (debt_nonneg (exterior m.first m.rest))
    rw [excess,← hb,candidate,alpha,A,P] at he
    unfold spent alpha
    linarith [congrArg (fun x => x*√3) heul]
  have h1 : m.outline ≤ 2*(m.b:ℝ)+alpha := by linarith [Nat.cast_nonneg (α:=ℝ) (flags m.tiles)]
  have h2 := short_border m.paved.lengths h1
  have hs0 : flagged (m.first::m.rest)=0 := by
    unfold flagged
    apply List.sum_eq_zero
    intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    exact ite_eq_right (not_le.mpr (h2 a ha))
  have hv := m.paved.flag_parity
  rw [hs0] at hv
  have h3 : (flags m.tiles:ℝ) < 2 := by
    unfold alpha at ht
    linarith [rt3_bounds.1]
  have h4 : flags m.tiles < 2 := by exact_mod_cast h3
  have hz : flags m.tiles = 0 := by omega
  refine ⟨h2,?_⟩
  intro f hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  exact flags_zero hz a ha

theorem closed_alternatives (hn : 2 ≤ n) (h : m.excess ≤ alpha) (hs : m.StrictStar) :
    (m.b=bestSteps n ∧ m.error ≤ 1/2 ∧
      (∀ r ∈ m.first::m.rest, r.len < 2*√2) ∧ (∀ f ∈ faces m.tiles, f.a < 2*√2)) ∨
    (m.excess=alpha ∧ m.Sharp (bestSteps n+1)) := by
  rcases m.closed_steps hn h hs with ⟨hb,he⟩|h'
  · exact Or.inl ⟨hb,he,m.retained_short h hb he⟩
  exact Or.inr h'

end Mesh

/-- Squared Euclidean distances in actual coordinates. -/
def sqDist (p q : ℝ × ℝ) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2

/-- Every pair below the graph cutoff admits a strictly empty diameter disk. -/
theorem diameter_clear (p q z : ℝ × ℝ) (h : sqDist p q < 8)
    (hp : 4 ≤ sqDist z p) (hq : 4 ≤ sqDist z q) :
    sqDist p q / 4 < sqDist z ((p.1+q.1)/2,(p.2+q.2)/2) := by
  simp only [sqDist] at *
  linarith

end GroemerDisks
end
