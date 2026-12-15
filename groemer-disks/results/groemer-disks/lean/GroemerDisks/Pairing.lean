module
public import GroemerDisks.SweepCount
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

def Sound (fs : List (Flag S h)) :=
  ∀ a ∈ fs, a.facet.exposed ∨ a.dir.swap ∈ fs.map Flag.dir

theorem Flag.ne (a : Flag S h) : a.dir.swap ≠ a.dir := by
  intro h
  exact a.cell.edge.ne.symm (congrArg Prod.fst h)

theorem pair_flags (g : Regular S h) (fs : List (Flag S h))
    (nod : (fs.map Flag.dir).Nodup) (hs : Sound fs) :
    ∃ l, Dual l ∧ (fs.map Flag.facet).Perm l := by
  cases fs with
  | nil => exact ⟨[],.nil,.nil⟩
  | cons a fs =>
    rw [List.map_cons,List.nodup_cons] at nod
    by_cases has : a.dir.swap ∈ fs.map Flag.dir
    · obtain ⟨b,hb,eq⟩ := List.mem_map.mp has
      obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hb
      have hp : (a::(s++b::t)).Perm (a::b::(s++t)) := List.Perm.cons _ List.perm_middle
      have hn := (hp.map Flag.dir).nodup_iff.mp (List.nodup_cons.mpr nod)
      simp only [List.map_cons,List.nodup_cons] at hn
      have hh : Sound (s++t) := by
        intro u hu
        have hx : u.dir ∈ (s++t).map Flag.dir := List.mem_map_of_mem hu
        rcases hs u (hp.mem_iff.mpr (by simp only [List.mem_cons]; exact .inr (.inr hu))) with h|h
        · exact .inl h
        right
        have he := (hp.map Flag.dir).mem_iff.mp h
        simp only [List.map_cons,List.mem_cons] at he
        rcases he with he|he|he
        · have e : b.dir=u.dir := by rw [eq,← he,Prod.swap_swap]
          exact False.elim (hn.2.1 (e.symm ▸ hx))
        · have e : a.dir=u.dir := Prod.swap_injective (eq.symm.trans he.symm)
          exact False.elim (hn.1 (List.mem_cons_of_mem _ (e.symm ▸ hx)))
        exact he
      obtain ⟨l,hl,perm⟩ := pair_flags g (s++t) hn.2.2 hh
      exact ⟨_,.across (a.across g b eq.symm) hl,
        (hp.map Flag.facet).trans (.cons _ (.cons _ perm))⟩
    have hex : a.facet.exposed := by
      rcases hs a (by simp) with h|h
      · exact h
      rw [List.map_cons,List.mem_cons] at h
      exact False.elim (has (h.resolve_left a.ne))
    have hh : Sound fs := by
      intro u hu
      rcases hs u (List.mem_cons_of_mem _ hu) with h|h
      · exact .inl h
      rw [List.map_cons,List.mem_cons] at h
      rcases h with h|h
      · exact False.elim (has (by rw [← h,Prod.swap_swap]; exact List.mem_map_of_mem hu))
      exact .inr h
    obtain ⟨l,hl,perm⟩ := pair_flags g fs nod.2 hh
    exact ⟨_,.border hex hl,.cons _ perm⟩
termination_by fs.length
decreasing_by all_goals subst_vars; simp_all only [List.length_cons,List.length_append]; omega

theorem acute_exposed {u v : ℂ} (hh : 0 < det u v) (hc : corner u v ≤ π/2) :
    0 ≤ -dot u v := by
  rw [← dot_cosine]
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (cos_nonneg_of_mem_Icc ⟨by linarith [(corner_pos hh),pi_pos],hc⟩)

def Ready (ts : List (Panel S h)) :=
  ∀ a ∈ ts, (a.q,a.p) ∉ arcs ts → a.t.X ≤ π/2

theorem Ready.test {ts : List (Panel S h)} (g : Regular S h) (n : (arcs ts).Nodup)
    (hready : Ready ts) : LocalTest (ts.map Panel.t) := by
  have eq : (ts.flatMap Panel.flags).map Flag.dir = arcs ts := by
    rw [List.map_flatMap]; rfl
  have hh : Sound (ts.flatMap Panel.flags) := by
    intro f hf
    rw [eq]
    obtain ⟨a,ha,hf⟩ := List.mem_flatMap.mp hf
    have s := a.t.sum
    have y : a.t.Y ≤ a.t.X := a.t.xy
    have z : a.t.Z ≤ a.t.X := a.t.xz
    have yp : 0 < a.t.Y := (corner_pos a.t.poswu)
    have zp : 0 < a.t.Z := (corner_pos a.t.pos)
    simp only [Panel.flags,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · apply or_iff_not_imp_right.mpr
      intro h
      have hx := acute_exposed a.t.posvw (hready a ha h)
      rw [a.veq,a.weq] at hx
      exact hx
    · left
      have hx := acute_exposed a.t.poswu (show a.t.Y ≤ π/2 by linarith)
      rw [a.weq,a.ueq] at hx
      exact hx
    left
    have hx := acute_exposed a.t.pos (show a.t.Z ≤ π/2 by linarith)
    rw [a.ueq,a.veq] at hx
    exact hx
  obtain ⟨l,hl,hp⟩ := pair_flags g _ (by rw [eq]; exact n) hh
  simp only [List.map_flatMap,Panel.facets] at hp
  rw [LocalTest,List.flatMap_map]
  exact ⟨l,hl,hp⟩

end GroemerDisks.Plane.Net
end

