module
public import GroemerDisks.LayersFromSites
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Route (p : ℂ) : List Arc → ℂ → Prop
  | [], q => p=q
  | e::l, q => p=e.1 ∧ Route e.2 l q

def Tour (w : List Arc) := ∃ p, Route p w p

theorem route_append (p q : ℂ) (w v : List Arc) :
    Route p (w++v) q ↔ ∃ z, Route p w z ∧ Route z v q := by
  induction w generalizing p with
  | nil => simp [Route]
  | cons e l ih =>
    simp only [List.cons_append,Route,ih]
    exact ⟨fun ⟨hp,z,hz,hq⟩ => ⟨z,⟨hp,hz⟩,hq⟩,fun ⟨z,⟨hp,hz⟩,hq⟩ => ⟨hp,z,hz,hq⟩⟩

theorem Tour.cycle (a : Tour (w++v)) : Tour (v++w) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨z,hz,hp⟩ := (route_append ..).mp hp
  exact ⟨z,(route_append ..).mpr ⟨p,hp,hz⟩⟩

theorem tour_cons : Tour ((p,q)::w) ↔ Route q w p := by simp [Tour,Route]

theorem Tour.cut (h : Tour ((p,q)::w)) (r : ℂ) : Tour (detour p q r w) := by
  rw [detour,tour_cons,Route]
  exact ⟨rfl,tour_cons.mp h⟩

theorem assemble_rotate {ts : List Tri} (h : Assembly ts ((v++w).map vec)) :
    Assembly ts ((w++v).map vec) := by
  rw [List.map_append] at h ⊢
  exact Assembly.cycle h

theorem glue_triangle {ts : List Tri} {u v z : ℂ} {a : Tri} {l : List ℂ}
    (hv : v ≠ 0) (hz : z ≠ 0) (h : Assembly [a] [u,v,z])
    (k : Assembly ts ((-z)::(-v)::l)) : Assembly (a::ts) (u::l) := by
  have hh : Assembly (a::ts) ([u,v] ++ z::(-z)::(-v)::l) := Assembly.join h k
  have h1 := Assembly.erase hz (Assembly.cycle (a:=[u,v]) (b:=z::(-z)::(-v)::l) hh)
  have h2 : Assembly (a::ts) ((-v)::l++[u]++[v]) := by
    change Assembly (a::ts) ((-v)::(l ++ [u,v])) at h1
    simpa using h1
  have h3 := Assembly.cycle (a:=(-v)::l++[u]) (b:=[v]) h2
  have h4 := Assembly.erase hv h3
  exact Assembly.cycle (a:=l) (b:=[u]) h4

theorem Opening.glue {a : Panel S h} (o : Opening a p q r)
    (h : Assembly (ts.map Panel.t) ((detour p q r w).map vec)) :
    Assembly ((a::ts).map Panel.t) (((p,q)::w).map vec) := by
  apply glue_triangle (v:=r-q) (z:=p-r) (sub_ne_zero.mpr o.cell.cycle.edge.ne.symm)
    (sub_ne_zero.mpr o.cell.cycle.cycle.edge.ne.symm) o.word
  rw [neg_sub,neg_sub]
  exact h

theorem Balanced.rim_unique (b : Balanced ts w) : w.Nodup :=
  List.Nodup.of_map _ (List.nodup_append.mp b.unique).2.1

theorem Balanced.tree_flip (b : Balanced ([] : List (Panel S h)) w) (he : (p,q) ∈ w) :
    (q,p) ∈ w := by
  have hf := b.flip (q,p) (List.mem_append_right _ ((mem_flip _).mpr he))
  exact (mem_flip _).mp hf

theorem tree_leaf (a : Patch U ([] : List (Panel S h)) w) (hne : w ≠ []) :
    ∃ p q, (q,p) ∈ w ∧ mult w p ≤ 1 := by
  have hs : roots w ⊆ U := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact (a.both e.swap (List.mem_append_right _ (List.mem_map_of_mem he))).2
  have hw : innerWord (roots w) w=w := by
    apply List.filter_eq_self.mpr
    rintro ⟨p,q⟩ he
    apply decide_eq_true
    exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,he,rfl⟩),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,a.bal.tree_flip he,rfl⟩)⟩
  have h1 := a.restrict hs (by simp [Inside,arcs])
  rw [hw] at h1
  have h2 := h1.chi (fun _ => 0) (fun _ _ => rfl)
  have h3 : (roots w).Nonempty := by
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil w hne
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem he)⟩
  have h4 := card_pos.mpr (h3.image (fun _ => (0:ℂ)))
  by_contra! bad
  have hh : ∑ _ ∈ roots w, 2 ≤ ∑ x ∈ roots w, (w.map Prod.fst).count x := by
    apply sum_le_sum
    intro x hx
    obtain ⟨⟨p,q⟩,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact bad p q (a.bal.tree_flip he)
  rw [sum_const,smul_eq_mul,roots,List.sum_toFinset_count_eq_length,List.length_map] at hh
  unfold roots at *
  omega

end GroemerDisks.Plane.Net
end

