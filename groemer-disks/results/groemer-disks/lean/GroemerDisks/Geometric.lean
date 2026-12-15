module
public import GroemerDisks.Reduction
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

def objective (S : Finset ℂ) := hullArea S + hullLength S + π

def tris (ts : List (Panel S h)) := ts.map fun a => a.t.face

theorem surface_eq (ts : List (Panel S h)) : surface ts = areaSum (tris ts) := by
  simp [surface,areaSum,tris,Function.comp_def]

theorem Balanced.length {ts : List (Panel S h)} {w} (hs : separated S)
    (b : Balanced ts w) : 2*(w.length:ℝ) ≤ perimeter (w.map vec) := by
  have aux : ∀ e ∈ w, 2 ≤ ‖vec e‖ := by
    rintro ⟨x,y⟩ he
    have l := b.side he
    simpa only [vec,dist_eq_norm] using hs y l.right x l.left l.ne.symm
  clear b
  induction w with
  | nil => simp [perimeter]
  | cons a w ih =>
    specialize ih (fun e he => aux _ (List.mem_cons_of_mem _ he))
    have ha := aux a (by simp)
    simp only [perimeter,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one] at ih ⊢
    linarith

theorem removal_price (ts : List (Panel S h)) (ha : ∀ a ∈ ts, π/2 ≤ a.t.X) :
    stretchSum (tris ts) ≤ surface ts ∧ (surface ts ≤ stretchSum (tris ts) → ts=[]) := by
  induction ts with
  | nil => simp [surface,stretchSum,tris]
  | cons a l ih =>
    specialize ih (fun e he => ha _ (List.mem_cons_of_mem _ he))
    have hx := a.t.face.trim_cost (ha a (by simp))
    have hh := mul_pos (show 0 < β by linarith [beta_bounds.1])
      (sub_pos.mpr a.t.face.xpi)
    have hl : stretchSum (tris (a::l)) < surface (a::l) := by
      simp only [tris,surface,stretchSum,List.map_cons,List.sum_cons] at ih ⊢
      linarith [ih.1]
    exact ⟨hl.le,fun h => False.elim (hl.not_ge h)⟩

theorem pure_faces {fs : List Face} (h : Paired fs)
    (ha : areaSum fs ≤ (fs.length:ℝ)*√3) : ∀ a ∈ fs, a.Equi := by
  have hb : 0 < β := by linarith [beta_bounds.1]
  have hz : errSum fs ≤ 0 := nonpos_of_mul_nonpos_right (by linarith [grouped_area h]) hb
  have hs := face_slack h (ha.trans (le_add_of_nonneg_right
    (mul_nonneg hb.le (err_nonneg fs))))
  intro a hmem
  rcases hs a hmem with he|he
  · exact he
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hmem
  rw [show errSum (u++a::v)=errSum u+(a.dev+errSum v) by simp [errSum]] at hz
  have h1 : a.x-π/3 ≤ a.dev := le_max_left _ _
  linarith [err_nonneg u,err_nonneg v,pi_pos,he.1]

variable {ts kept cut : List (Panel S h)} {w out : List Arc}

theorem Reduced.paired (g : Regular S h) (r : Reduced ts w cut kept out) :
    Paired (tris kept) := by
  have hh := (r.finished.test g (List.nodup_append.mp r.balance.unique).1).paired
  simpa only [tris,List.map_map,Function.comp_def] using hh

theorem Reduced.euler (g : Regular S h) (c : Complete ts) (hn : S.Nonempty)
    (hw : w.Perm (rim S)) (r : Reduced ts w cut kept out) :
    kept.length+out.length+2=2*S.card := by
  have ht := r.order.length_eq
  rw [List.length_append] at ht
  rw [r.count,hw.length_eq]
  have := c.euler g hn
  omega

theorem Reduced.identity (g : Regular S h) (c : Complete ts) (hw : w.Perm (rim S))
    (r : Reduced ts w cut kept out) :
    objective S = areaSum (tris kept) + perimeter (out.map vec) +
      (surface cut - stretchSum (tris cut)) + π := by
  have ha : surface ts = surface cut + surface kept := by
    have h1 := (r.order.map fun a => a.t.face.area).sum_eq
    rw [List.map_append,List.sum_append] at h1
    exact h1
  have hp : hullLength S = perimeter (w.map vec) :=
    ((hw.symm.map vec).map fun z => ‖z‖).sum_eq
  rw [objective,c.area g,ha,hp,r.length,surface_eq kept]
  unfold tris
  ring

/-- The lower bound including an explicit angular error and the strict
price of removing any triangle. No fan, paving or angle sorting is assumed. -/
theorem Reduced.estimate (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : S.Nonempty) (hw : w.Perm (rim S)) (r : Reduced ts w cut kept out) :
    candidate S.card out.length + π + β * errSum (tris kept) +
      (surface cut - stretchSum (tris cut)) ≤ objective S := by
  rw [r.identity g c hw]
  have hr : ((tris kept).length:ℝ)+out.length+2=2*(S.card:ℝ) := by
    rw [tris,List.length_map]
    exact_mod_cast r.euler g c hn hw
  unfold candidate alpha
  linarith [grouped_area (r.paired g),r.balance.length hs,congrArg (fun x => x*√3) hr]

def Ideal (ts : List (Panel S h)) (k : ℕ) :=
  (rim S).length=k ∧ hullLength S=2*(k:ℝ) ∧ ∀ a ∈ ts, unitTriangle a.t

theorem Reduced.lower (g : Regular S h) (c : Complete ts) (hs : separated S)
    (hn : S.Nonempty) (hw : w.Perm (rim S)) (r : Reduced ts w cut kept out)
    {k : ℕ} (hk : k ≤ out.length) :
    candidate S.card k + π ≤ objective S ∧
    (objective S ≤ candidate S.card k + π → cut=[] ∧ Ideal ts k) := by
  have hl := r.estimate g c hs hn hw
  have hm := candidate_mono S.card hk
  have ht := removal_price cut r.angles
  have he := mul_nonneg (show 0 ≤ β by linarith [beta_bounds.1]) (err_nonneg (tris kept))
  refine ⟨by linarith [ht.1],?_⟩
  intro ho
  have hc : cut=[] := ht.2 (by linarith)
  have len : out.length=k := by
    by_contra hne
    have hlt : (k:ℝ) < out.length := by exact_mod_cast lt_of_le_of_ne hk (Ne.symm hne)
    unfold candidate at ho hl
    linarith [mul_lt_mul_of_pos_left hlt alpha_pos,ht.1]
  have hlen : (rim S).length=k := by
    have := r.count
    rw [hc,hw.length_eq] at this
    simpa using this.symm.trans len
  have hp := r.balance.length hs
  have hb := r.euler g c hn hw
  rw [len] at hp hb
  have hr : ((tris kept).length:ℝ)+k+2=2*(S.card:ℝ) := by
    rw [tris,List.length_map]; exact_mod_cast hb
  have hcand : candidate S.card k = (tris kept).length*√3 + 2*(k:ℝ) := by
    unfold candidate alpha
    linarith [congrArg (fun x => x*√3) hr]
  rw [r.identity g c hw,hcand] at ho
  have heq := pure_faces (r.paired g) (by linarith [ht.1])
  have hper : perimeter (out.map vec)=2*(k:ℝ) := by
    linarith [ht.1,grouped_area (r.paired g)]
  have hl' := r.length
  rw [hc] at hl'
  simp only [stretchSum,List.map_nil,List.sum_nil,add_zero] at hl'
  refine ⟨hc,hlen,?_,?_⟩
  · rw [hullLength,← hper,hl']
    exact ((hw.symm.map vec).map fun z => ‖z‖).sum_eq
  intro a ha
  have hmem := r.order.mem_iff.mp ha
  rw [hc,List.nil_append] at hmem
  exact a.t.sharp.mp (heq _ (List.mem_map.mpr ⟨a,hmem,rfl⟩))

end GroemerDisks.Plane.Net
end

