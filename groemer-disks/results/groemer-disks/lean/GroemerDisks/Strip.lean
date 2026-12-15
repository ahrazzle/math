module
public import GroemerDisks.OpenFace
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Middle (U : Finset ℂ) (ts : List (Panel S h)) (w : List Arc) :=
  U.filter fun p => p ∉ w.map Prod.fst ∧ Occupied ts w p

theorem middle_iff : p ∈ Middle U ts w ↔ p ∈ U ∧ p ∉ w.map Prod.fst ∧ Occupied ts w p :=
  mem_filter

theorem middle_sub : Middle U ts w ⊆ U := filter_subset _ _

theorem Patch.interior (a : Patch U ts w) : Middle U ts w ⊆ Net.interior S w := by
  intro p hp
  obtain ⟨hu,hp,_⟩ := middle_iff.mp hp
  exact inside_iff.mpr ⟨a.sub hu,hp⟩

theorem Patch.gap (a : Patch U ts w) (hp : p ∈ w.map Prod.fst) :
    ∃ q, Link S h p q ∧ (p,q) ∉ arcs ts := by
  obtain ⟨⟨q,x⟩,he,rfl⟩ := List.mem_map.mp (a.bal.ends.mem_iff.mp hp)
  refine ⟨q,(a.bal.side he).symm,?_⟩
  intro hf
  exact (List.nodup_append.mp a.bal.unique).2.2 _ hf _
    (List.mem_map.mpr ⟨(q,x),he,rfl⟩) rfl

def Missing (I : Finset ℂ) (ts : List (Panel S h)) :=
  ∀ p, p ∉ I → (∃ x, (p,x) ∈ arcs ts) → ∃ q, Link S h p q ∧ (p,q) ∉ arcs ts

theorem Patch.missing (a : Patch U ts w) : Missing (Middle U ts w) ts := by
  rintro p hp ⟨q,hq⟩
  apply a.gap
  by_contra hn
  have he : (p,q) ∈ graph ts w := List.mem_append_left _ hq
  exact hp (middle_iff.mpr ⟨a.sites _ he,hn,q,he⟩)

theorem Patch.strip {ts : List (Panel S h)} {w : List Arc} (g : Regular S h) (a : Patch U ts w) (hi : I ⊆ U) (hm : Missing I ts) :
    ∃ (old kept : List (Panel S h)) (v : List Arc),
      ts.Perm (old++kept) ∧ Inside I kept ∧ Patch I kept v ∧
      (innerWord I (graph ts w)).length = 3*kept.length+v.length := by
  by_cases ht : Inside I ts
  · refine ⟨[],ts,_,.refl _,ht,a.restrict hi ht,?_⟩
    rw [← graph_inner ht,graph,List.length_append,arc_length,List.length_map]
  have hbad : ∃ p, p ∉ I ∧ ∃ x, (p,x) ∈ arcs ts := by
    by_contra! h
    apply ht
    rintro ⟨p,q⟩ he
    obtain ⟨r,_,hr,_⟩ := arc_info he
    exact ⟨by_contra fun hn => h p hn _ he,by_contra fun hn => h q hn _ hr⟩
  obtain ⟨p,hp,hout⟩ := hbad
  obtain ⟨q,eq,hq⟩ := hm p hp hout
  obtain ⟨y,hy,hno⟩ := fan_gap g eq hq hout
  obtain ⟨b,hb,r,op⟩ := open_at hy
  obtain ⟨x,z,ew⟩ := List.mem_iff_append.mp (a.bal.on_rim hy hno)
  obtain ⟨s,t,et⟩ := List.mem_iff_append.mp hb
  have pt : ts.Perm (b::(s++t)) := et ▸ List.perm_middle
  have pw : w.Perm ((y,p)::(x++z)) := ew ▸ List.perm_middle
  have now := op.pop (a.move pt pw)
  have hh : (graph ts w).Perm (graph (b::(s++t)) ((y,p)::(x++z))) :=
    (pt.flatMap_right Panel.arcs).append (pw.map Prod.swap)
  have sub : arcs (s++t) ⊆ arcs ts := fun _ he =>
    (pt.flatMap_right Panel.arcs).mem_iff.mpr (List.mem_append_right _ he)
  have miss : Missing I (s++t) := by
    rintro u hu ⟨v,hv⟩
    obtain ⟨j,ej,hj⟩ := hm u hu ⟨v,sub hv⟩
    exact ⟨_,ej,fun h => hj (sub h)⟩
  obtain ⟨os,ks,l,perm,inside,lower,cnt⟩ := now.strip g hi miss
  refine ⟨b::os,ks,l,pt.trans (.cons _ perm),inside,lower,?_⟩
  exact (hh.filter (fun e => decide (Within I e))).length_eq.trans
    ((inner_count op hp _ _).trans cnt)
termination_by ts.length
decreasing_by rw [et]; simp

theorem Patch.internal_count (_a : Patch U ts w) :
    (innerWord (Middle U ts w) (graph ts w)).length =
      hits (Middle U ts w) (Middle U ts w) (arcs ts) := by
  let I := Middle U ts w
  have hz : innerWord I (w.map Prod.swap) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨he,h1,h2⟩ := mem_inner.mp he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact (middle_iff.mp h2).2.1 (List.mem_map_of_mem hx)
  rw [graph,show innerWord I (arcs ts ++ w.map Prod.swap) =
      innerWord I (arcs ts) ++ innerWord I (w.map Prod.swap) from List.filter_append ..,hz,
    List.append_nil]
  unfold innerWord hits
  congr 2
  funext e
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

end GroemerDisks.Plane.Net
end

