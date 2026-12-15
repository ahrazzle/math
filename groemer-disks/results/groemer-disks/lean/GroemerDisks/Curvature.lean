module
public import GroemerDisks.Star
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

open scoped Classical

def hits (A B : Finset ℂ) (l : List Arc) :=
  (l.filter fun e => decide (e.1 ∈ A ∧ e.2 ∈ B)).length

theorem hits_append (A B : Finset ℂ) (l k : List Arc) :
    hits A B (l++k) = hits A B l + hits A B k := by
  simp only [hits,List.filter_append,List.length_append]

variable {ts : List (Panel S h)} {w : List Arc}

theorem hits_max (b : Balanced ts w) {A B : Finset ℂ} (sub : A ⊆ B) :
    hits A B (arcs ts) + A.card ≤ A.card * B.card := by
  let l := (arcs ts).filter fun e => decide (e.1 ∈ A ∧ e.2 ∈ B)
  let diag := A.toList.map (fun x => (x,x))
  have he {e : Arc} (hh : e ∈ l) : e ∈ arcs ts ∧ e.1 ∈ A ∧ e.2 ∈ B := by
    simpa only [l,List.mem_filter,decide_eq_true_eq] using hh
  have hn : (l++diag).Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_append.mp b.unique).1.filter _,
      (nodup_toList A).map (fun _ _ e => congrArg Prod.fst e),?_⟩
    rintro e hl _ hd rfl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
    exact (b.real _ (List.mem_append_left _ (he hl).1)).ne rfl
  have hh : l++diag ⊆ (A ×ˢ B).toList := by
    intro e hl
    rw [mem_toList,mem_product]
    rcases List.mem_append.mp hl with h|h
    · exact (he h).2
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact ⟨mem_toList.mp hx,sub (mem_toList.mp hx)⟩
  simpa only [hits,l,List.length_append,diag,List.length_map,length_toList,card_product] using
    hn.length_le_of_subset hh

theorem Panel.incidence (a : Panel S h) (A : Finset ℂ) :
    2*hits A S a.arcs ≤ 3+hits A A a.arcs := by
  by_cases hp : a.p ∈ A <;> by_cases hq : a.q ∈ A <;> by_cases hr : a.r ∈ A <;>
    simp [hits,arcs,hp,hq,hr,a.cell.first,a.cell.second,a.cell.third]

theorem hit_twice (ts : List (Panel S h)) (A : Finset ℂ) :
    2*hits A S (arcs ts) ≤ 3*ts.length+hits A A (arcs ts) := by
  induction ts with
  | nil => simp [hits,arcs]
  | cons a l ih =>
    rw [arcs_cons,hits_append,hits_append,List.length_cons]
    have := a.incidence A
    omega

theorem Panel.mark_estimate (a : Panel S h) (A : Finset ℂ) :
    (∑ x ∈ A, angleAt x a) ≤ hits A S a.arcs * (π/3) + a.t.face.dev := by
  have hx := a.t.face.dev_eq
  rw [show a.t.face.x=a.t.X from rfl,
      show a.t.face.y=max a.t.Y a.t.Z from rfl,show a.t.face.z=min a.t.Y a.t.Z from rfl] at hx
  have hsum := a.t.sum
  have hp : |a.t.X-π/3| ≤ a.t.face.dev := hx.symm ▸ le_max_left _ _
  have hq : |a.t.Y-π/3| ≤ a.t.face.dev ∧ |a.t.Z-π/3| ≤ a.t.face.dev := by
    rw [hx]
    rcases le_total a.t.Y a.t.Z with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact ⟨le_max_of_le_right (le_max_right ..),le_max_of_le_right (le_max_left ..)⟩
    rw [min_eq_right h,max_eq_left h]
    exact ⟨le_max_of_le_right (le_max_left ..),le_max_of_le_right (le_max_right ..)⟩
  simp only [abs_le] at hp hq
  simp only [angleAt,markAt,Finset.sum_add_distrib,Finset.sum_ite_eq]
  by_cases ha : a.p ∈ A <;> by_cases hb : a.q ∈ A <;> by_cases hc : a.r ∈ A <;>
    simp [hits,arcs,ha,hb,hc,a.cell.first,a.cell.second,a.cell.third] <;> linarith

theorem marked_sum (ts : List (Panel S h)) (A : Finset ℂ) :
    (∑ x ∈ A, (ts.map (angleAt x)).sum) ≤
      hits A S (arcs ts) * (π/3) + errSum (tris ts) := by
  induction ts with
  | nil => simp [tris,arcs,errSum,hits]
  | cons a ts ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,arcs_cons,hits_append,
      Nat.cast_add,tris,errSum] at ih ⊢
    linarith [a.mark_estimate A]

theorem curvature (b : Balanced ts w) (oc : ∀ x ∈ S, Occupied ts w x)
    {A : Finset ℂ} (ha : A ⊆ interior S w) :
    6*(A.card:ℝ) * (π/3) ≤ hits A S (arcs ts) * (π/3) + errSum (tris ts) := by
  have hh := Finset.sum_le_sum (s:=A) (fun x hx =>
    full_turn b (ha hx) (oc x (inside_iff.mp (ha hx)).1))
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  exact le_trans (by linarith : 6*(A.card:ℝ)*(π/3) ≤ (∑ x ∈ A, (ts.map (angleAt x)).sum))
    (marked_sum ts A)

end GroemerDisks.Plane.Net
end

