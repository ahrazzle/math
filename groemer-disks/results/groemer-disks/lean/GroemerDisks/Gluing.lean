module
public import GroemerDisks.Tours
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

theorem prune (a : Patch U ([] : List (Panel S h)) ((q,p)::(p,q)::w))
    (hm : mult ((q,p)::(p,q)::w) p ≤ 1) :
    Patch (U.erase p) ([] : List (Panel S h)) w := by
  have hb := a.bal.ends.count_eq p
  have ne := (a.bal.side (show (q,p) ∈ (q,p)::(p,q)::w by simp)).ne
  unfold mult at hm
  simp [ne] at hm hb
  have h1 : p ∉ w.map Prod.fst := List.count_eq_zero.mp (by omega)
  have h2 : p ∉ w.map Prod.snd := List.count_eq_zero.mp (by omega)
  have he : innerWord (U.erase p) w=w := by
    apply List.filter_eq_self.mpr
    intro e he
    have hh := a.both e.swap (List.mem_append_right _ (List.mem_map_of_mem
      (show e ∈ (q,p)::(p,q)::w by simp [he])))
    exact decide_eq_true (show Within _ _ from
      ⟨mem_erase.mpr ⟨fun h => h1 (List.mem_map.mpr ⟨_,he,h⟩),hh.2⟩,
       mem_erase.mpr ⟨fun h => h2 (List.mem_map.mpr ⟨_,he,h⟩),hh.1⟩⟩)
  have hc := a.restrict (erase_subset p U) (by simp [Inside,arcs])
  have eq : innerWord (U.erase p) ((q,p)::(p,q)::w)=w := by
    simp [innerWord,Within] at he ⊢
    exact he
  rw [eq] at hc
  exact hc

theorem tree_glue (hs : separated S) {U : Finset ℂ} {w : List Arc}
    (a : Patch U ([] : List (Panel S h)) w) (ht : Tour w) :
    Assembly [] (w.map vec) := by
  by_cases h : w=[]
  · subst w; exact .empty
  obtain ⟨p,q,he,hm⟩ := tree_leaf a h
  obtain ⟨s,t,hw⟩ := List.mem_iff_append.mp he
  have pw : w.Perm ((q,p)::(t++s)) := by
    rw [hw]; exact List.perm_middle.trans (.cons _ List.perm_append_comm)
  have hh : Tour ((q,p)::(t++s)) := by
    rw [hw] at ht
    exact ht.cycle
  have ha := a.move (.refl _) pw
  have h1 := ha.bal.tree_flip (List.mem_cons_self ..)
  have h2 : mult ((q,p)::(t++s)) p ≤ 1 := by
    unfold mult; rw [← (pw.map Prod.fst).count_eq]; exact hm
  have hn := a.bal.side he
  have ht' := tour_cons.mp hh
  have h3 : ∃ l, t++s=(p,q)::l := by
    generalize (t++s)=l at ht' h1 h2
    cases l with
    | nil => exact False.elim (hn.ne.symm ht')
    | cons e l =>
      have hp : p=e.1 := ht'.1
      have heq := one_target Prod.fst h2 (show e ∈ (q,p)::e::l by simp) h1 hp.symm rfl
      exact ⟨l,by rw [heq]⟩
  obtain ⟨l,hl⟩ := h3
  rw [hl] at ha h2 ht'
  have ih := tree_glue hs (prune ha h2) ⟨q,ht'.2⟩
  have hz : 2 ≤ ‖p-q‖ := by rw [← dist_eq_norm]; exact hs _ hn.right _ hn.left hn.ne.symm
  rw [hw]
  apply assemble_rotate (w:=s) (v:=(q,p)::t)
  rw [List.cons_append,hl]
  have hg := Assembly.join (Assembly.pair (p-q) hz) ih
  rw [neg_sub] at hg
  exact hg
termination_by w.length
decreasing_by
  have h := pw.length_eq
  rw [hl] at h
  simp only [List.length_cons] at h
  omega

theorem exposed_exists (a : Patch U ts w) (hn : ts ≠ []) :
    ∃ p q, (p,q) ∈ arcs ts ∧ (p,q) ∈ w := by
  by_contra! bad
  have symm (p q) (he : (p,q) ∈ arcs ts) : (q,p) ∈ arcs ts :=
    by_contra fun h => bad p q he (a.bal.on_rim he h)
  have hu := (List.nodup_append.mp a.bal.unique).1
  have hp : (arcs ts).Perm ((arcs ts).map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup hu (hu.map Prod.swap_injective)).mpr
    rintro ⟨p,q⟩
    rw [mem_flip]
    exact ⟨symm p q,symm q p⟩
  have hh := (hp.map cross).sum_eq
  rw [flip_cross,internal_area] at hh
  linarith [surface_pos (List.length_pos_iff.mpr hn)]

/-- Every coherent tour of a patch is an assembly. This result permits
repeated vertices and edges traversed once in each direction. -/
theorem Patch.assemble (hs : separated S) {ts : List (Panel S h)} {w : List Arc}
    (a : Patch U ts w) (ht : Tour w) :
    Assembly (ts.map Panel.t) (w.map vec) := by
  by_cases hn : ts=[]
  · subst ts; exact tree_glue hs a ht
  obtain ⟨p,q,he,hw⟩ := exposed_exists a hn
  obtain ⟨b,hb,r,o⟩ := open_at he
  obtain ⟨s,t,et⟩ := List.mem_iff_append.mp hb
  obtain ⟨x,y,ew⟩ := List.mem_iff_append.mp hw
  have pt : ts.Perm (b::(s++t)) := et ▸ List.perm_middle
  have pw : w.Perm ((p,q)::(y++x)) := ew ▸
    List.perm_middle.trans (.cons _ List.perm_append_comm)
  rw [ew] at ht ⊢
  have tour : Tour ((p,q)::(y++x)) := ht.cycle
  have ih := Patch.assemble hs (o.pop (a.move pt pw)) (tour.cut r)
  apply assemble_rotate (w:=x) (v:=(p,q)::y)
  exact .order (o.glue ih) (pt.symm.map Panel.t)
termination_by ts.length
decreasing_by rw [et]; simp

end GroemerDisks.Plane.Net
end

