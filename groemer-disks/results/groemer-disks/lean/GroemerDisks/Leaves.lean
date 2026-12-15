module
public import GroemerDisks.Strip
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Light (l : List Arc) (p : ℂ) := ∀ x y, (p,x) ∈ l → (p,y) ∈ l → x=y

def tiny (U : Finset ℂ) (l : List Arc) :=
  U.filter fun p => Light l p ∧ ∀ q, (p,q) ∈ l → Light l q

theorem Balanced.tiny_next (b : Balanced ts w) (a : Patch U ts w)
    (hp : p ∈ tiny U (graph ts w)) (he : (p,q) ∈ graph ts w) :
    q ∈ tiny U (graph ts w) := by
  obtain ⟨_,l,n⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨(a.both _ he).2,n _ he,?_⟩
  intro r hr
  rw [(n _ he) r p hr (b.flip _ he)]
  exact l

theorem middle_heavy (a : Patch U ts w) (hp : p ∈ Middle U ts w) :
    ¬Light (graph ts w) p := by
  obtain ⟨q,hq⟩ := interior_fan a.bal (a.interior hp) (middle_iff.mp hp).2.2
  obtain ⟨r,f,_,hr⟩ := arc_info hq
  exact fun l => f.cycle.edge.ne (l q r (List.mem_append_left _ hq)
    (a.bal.flip (r,p) (List.mem_append_left _ hr)))

theorem tiny_cost (a : Patch U ts w) (hm : (Middle U ts w).Nonempty) :
    (tiny U (graph ts w)).card + 2 + ts.length + w.length ≤ 2*U.card := by
  let D := tiny U (graph ts w)
  obtain ⟨x,hx⟩ := hm
  have no : x ∉ D := fun h => middle_heavy a hx (mem_filter.mp h).2.1
  let f := fun p => if p ∈ D then p else x
  have sub : insert x D ⊆ U.image f := by
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact mem_image.mpr ⟨_,(middle_iff.mp hx).1,by simp [f]⟩
    exact mem_image.mpr ⟨p,(mem_filter.mp h).1,by simp [f,h]⟩
  have loc (e : Arc) (he : e ∈ breaks ts w f) : e.1 ∈ D := by
    obtain ⟨he,ne⟩ := mem_filter.mp he
    by_contra h
    have n : e.2 ∉ D := fun h' => h (a.bal.tiny_next a h' (a.bal.flip e (mem_darts.mp he)))
    exact ne (by simp [f,h,n])
  have le : (breaks ts w f).card ≤ D.card := by
    apply card_le_card_of_injOn Prod.fst loc
    rintro ⟨p,q⟩ hp ⟨r,s⟩ hr h
    change p=r at h
    subst r
    exact Prod.ext rfl ((mem_filter.mp (loc _ hp)).2.1 q s
      (mem_darts.mp (mem_filter.mp hp).1) (mem_darts.mp (mem_filter.mp hr).1))
  have hh := card_le_card sub
  rw [card_insert_of_notMem no] at hh
  have := a.colors f
  change D.card+2+_+_ ≤ _
  omega

def mult (w : List Arc) (p : ℂ) := (w.map Prod.fst).count p

theorem one_target {l : List Arc} (f : Arc → ℂ)
    (hh : (l.map f).count p ≤ 1) {e z : Arc}
    (he : e ∈ l) (hz : z ∈ l) (h1 : f e=p) (h2 : f z=p) : e=z := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp he
  have perm : (u++e::v).Perm (e::(u++v)) := List.perm_middle
  rw [(perm.map f).count_eq,List.map_cons,h1,List.count_cons_self] at hh
  rcases List.mem_cons.mp (perm.mem_iff.mp hz) with h|h
  · exact h.symm
  have : 0 < ((u++v).map f).count p := List.count_pos_iff.mpr (List.mem_map.mpr ⟨_,h,h2⟩)
  omega

theorem light_bridge (g : Regular S h) (a : Patch U ts w) (hd : mult w p ≤ 1)
    (he : (p,q) ∈ w) (hr : (q,p) ∈ w) :
    Light (graph ts w) p := by
  have miss (x y : ℂ) (h : (x,y) ∈ w) : (y,x) ∉ arcs ts := fun hm =>
    (List.nodup_append.mp a.bal.unique).2.2 _ hm _ (List.mem_map.mpr ⟨_,h,rfl⟩) rfl
  have hi : (w.map Prod.snd).count p ≤ 1 := by rw [← a.bal.ends.count_eq]; exact hd
  have all (x : ℂ) (hx : (p,x) ∈ graph ts w) : x=q := by
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨z,hz,hn⟩ := fan_gap g (a.bal.side he) (miss _ _ hr) ⟨x,h⟩
      have hh := one_target Prod.snd hi (a.bal.on_rim hz hn) hr rfl rfl
      exact False.elim (miss _ _ he (hh ▸ hz))
    exact congrArg Prod.fst (one_target Prod.snd hi ((mem_flip _).mp h) hr rfl rfl)
  exact fun x y hx hy => (all x hx).trans (all y hy).symm

def roots (w : List Arc) := (w.map Prod.fst).toFinset
def busy (w : List Arc) := w.filter fun e => decide (2 ≤ mult w e.1)

theorem busy_count (w : List Arc) :
    (busy w).length + 2*(roots w).card ≤ 2*w.length := by
  let b := fun p => 2 ≤ mult w p
  have count (v : List Arc) (sub : v ⊆ w) :
      (v.filter fun e => decide (b e.1)).length =
      ∑ x ∈ roots w, (if b x then (v.map Prod.fst).count x else 0) := by
    induction v with
    | nil => simp
    | cons a l ih =>
      specialize ih (fun _ he => sub (List.mem_cons_of_mem _ he))
      have ha : a.1 ∈ roots w := List.mem_toFinset.mpr (List.mem_map_of_mem (sub (by simp)))
      have point (x : ℂ) :
          (if b x then ((a::l).map Prod.fst).count x else 0) =
          (if b x then (l.map Prod.fst).count x else 0) +
          (if a.1=x then (if b a.1 then 1 else 0) else 0) := by
        rw [List.map_cons,List.count_cons]
        by_cases h : a.1=x
        · subst x; simp; split <;> simp_all
        simp [h]
      simp_rw [point]
      rw [sum_add_distrib,sum_ite_eq,ite_eq_left ha,← ih]
      by_cases hb : b a.1 <;> simp [hb]
  have hh := Finset.sum_le_sum (s:=roots w) (f:=fun x =>
    (if b x then (w.map Prod.fst).count x else 0)+2)
    (g:=fun x => 2*(w.map Prod.fst).count x) (by
      intro x hx
      have := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
      unfold b mult
      split <;> omega)
  rw [sum_add_distrib,← count w (fun _ h => h),sum_const,smul_eq_mul,← Finset.mul_sum,
    roots,List.sum_toFinset_count_eq_length,List.length_map,mul_comm _ 2] at hh
  exact hh

end GroemerDisks.Plane.Net
end

