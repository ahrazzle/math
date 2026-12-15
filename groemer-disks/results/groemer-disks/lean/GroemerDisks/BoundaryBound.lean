module
public import GroemerDisks.Geometric
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

/-- The equality case is described by the original hull length and a
triangulation by equilateral triangles of side 2, possibly empty. -/
def UnitMesh (S : Finset ℂ) (k : ℕ) : Prop :=
  ∃ (h : Height) (ts : List (Panel S h)), Regular S h ∧ Complete ts ∧ Ideal ts k

theorem UnitMesh.value {k : ℕ} (hn : S.Nonempty) (hm : UnitMesh S k) :
    objective S = candidate S.card k + π := by
  obtain ⟨h,ts,g,c,hl,hp,ht⟩ := hm
  have count := c.euler g hn
  rw [hl] at count
  have eq : (ts.length:ℝ)+k+2=2*(S.card:ℝ) := by exact_mod_cast count
  have surf : surface ts = ts.length*√3 := by
    clear eq c count
    induction ts with
    | nil => simp [surface]
    | cons a ts ih =>
      have e := a.t.sharp.mpr (ht a (by simp))
      have ha : a.t.face.area=√3 := by
        rw [Face.area,e.1,e.2.2.2.2.1,e.2.2.2.2.2,sin_pi_div_three]
        ring
      specialize ih (fun b hb => ht b (List.mem_cons_of_mem _ hb))
      simp only [surface,List.map_cons,List.sum_cons,ha,List.length_cons,Nat.cast_add,
        Nat.cast_one] at ih ⊢
      linarith
  rw [objective,c.area g,hp,surf]
  unfold candidate alpha
  linarith [congrArg (fun x => x*√3) eq]

/-- An unconditional construction theorem for separated Euclidean sites.
One can prescribe any enumeration of the elementary directed hull segments. -/
theorem construct (hs : separated S) (hn : 2 ≤ S.card) {w : List Arc}
    (hw : w.Perm (rim S)) :
    ∃ (h : Height) (ts cut kept : List (Panel S h)) (out : List Arc),
      Regular S h ∧ Complete ts ∧ Reduced ts w cut kept out ∧
      LocalTest (kept.map Panel.t) ∧ kept.length+out.length+2=2*S.card := by
  obtain ⟨h,g⟩ := regular_exists S
  obtain ⟨ts,c⟩ := panels_exist g hs
  obtain ⟨cut,kept,out,r⟩ := reduce ts w ((c.balanced g).move (.refl _) hw.symm)
    (by rw [hw.length_eq]; exact rim_length g hn)
  have he := r.euler g c (Finset.card_pos.mp (by omega)) hw
  exact ⟨h,ts,cut,kept,out,g,c,r,
    r.finished.test g (List.nodup_append.mp r.balance.unique).1,he⟩

/-- A bound with a complete equality test, valid for every separated point
set, for any target step count no larger than the elementary hull count. -/
theorem boundary_bound (hs : separated S) (hn : 2 ≤ S.card) {k : ℕ}
    (hk : k ≤ (rim S).length) :
    candidate S.card k + π ≤ objective S ∧
    (objective S = candidate S.card k + π ↔ UnitMesh S k) := by
  have hu := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨_,_,_,_,_,g,c,r,_⟩ := construct hs hn (.refl _)
  obtain ⟨a,b⟩ := r.lower g c hs hu (.refl _) (by rw [r.count]; omega : k ≤ _)
  exact ⟨a,fun he => ⟨_,_,g,c,(b he.le).2⟩,UnitMesh.value hu⟩

theorem target (hs : separated S) (hn : 2 ≤ S.card)
    (hk : bestSteps S.card ≤ (rim S).length) :
    candidate S.card (bestSteps S.card) + π ≤ objective S ∧
    (objective S = candidate S.card (bestSteps S.card) + π ↔ UnitMesh S (bestSteps S.card)) :=
  boundary_bound hs hn hk

/-- Even if the original hull is short, a single forced removal can suffice. -/
theorem near_miss (hs : separated S) (hn : 2 ≤ S.card)
    {ts cut kept : List (Panel S h)} {out : List Arc}
    (g : Regular S h) (c : Complete ts) (r : Reduced ts (rim S) cut kept out)
    {k : ℕ} (hc : objective S ≤ candidate S.card k + π) :
    (rim S).length+cut.length < k ∨ (cut=[] ∧ Ideal ts k) := by
  rcases lt_or_ge out.length k with a|a
  · exact .inl (r.count ▸ a)
  exact .inr ((r.lower g c hs (Finset.card_pos.mp (by omega)) (.refl _) a).2 hc)

theorem first_value : candidate 121 37=74+203*√3 := by
  norm_num [candidate,alpha]; ring

theorem first_boundary (hs : separated S) (hn : S.card=121)
    (hb : 37 ≤ (rim S).length) :
    74+203*√3+π ≤ objective S ∧
    (objective S = 74+203*√3+π ↔ UnitMesh S 37) := by
  have hh := boundary_bound hs (by omega) hb
  rw [hn,first_value] at hh
  exact hh

/-- A strict improvement over the 121-disk candidate would require at most
36 sides even after every exposed obtuse face has been removed. -/
theorem first_obstruction (hs : separated S) (hn : S.card=121)
    (hc : objective S < 74+203*√3+π)
    {ts cut kept : List (Panel S h)} {out : List Arc} (g : Regular S h)
    (c : Complete ts) (r : Reduced ts (rim S) cut kept out) :
    (rim S).length + cut.length ≤ 36 := by
  by_contra! hlt
  have hle := (r.lower g c hs (Finset.card_pos.mp (by omega)) (.refl _)
    (show 37 ≤ out.length by rw [r.count]; omega)).1
  rw [hn,first_value] at hle
  exact hc.not_ge hle

end GroemerDisks.Plane.Net
end

