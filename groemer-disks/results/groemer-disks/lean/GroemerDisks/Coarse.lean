module
public import GroemerDisks.Circuit
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Outline (S : Finset ℂ) (x : ℂ) : List ℂ → ℂ → Prop
  | [], z => x=z ∧ x ∈ S
  | y::l, z => x ∈ S ∧ (∀ a ∈ S, 0 ≤ orient x y a) ∧ Outline S y l z

theorem Outline.first {l : List ℂ} (o : Outline S p l q) : p ∈ S := by
  cases l with
  | nil => exact o.2
  | cons => exact o.1

theorem Outline.expand {l : List ℂ} (o : Outline S p l q) :
    ∃ w : List Arc, Route p w q ∧ w ⊆ rim S ∧
      total w = shoelace p l/2 + perimeter (steps p l) := by
  induction l generalizing p with
  | nil => exact ⟨[],o.1,by simp,by simp [total,perimeter,steps,shoelace]⟩
  | cons y l ih =>
    obtain ⟨hp,hs,ho⟩ := o
    obtain ⟨u,hu,su,tu⟩ := elementary_chain hp ho.first hs
    obtain ⟨v,hv,sv,tv⟩ := ih ho
    refine ⟨u++v,(route_append ..).mpr ⟨y,hu,hv⟩,List.append_subset.mpr ⟨su,sv⟩,?_⟩
    rw [total_append,tu,tv]
    simp only [fee,cross,vec,shoelace,steps,perimeter,List.map_cons,List.sum_cons]
    ring

theorem Outline.wide {l : List ℂ} (o : Outline S p l p) (h : 0 < shoelace p l/2) :
    Wide S := by
  by_contra bad
  have hp := o.first
  have aux (xs : List ℂ) (x : ℂ) (a : Outline S x xs p) :
      shoelace x xs=det x p := by
    induction xs generalizing x with
    | nil =>
      rw [a.1]
      simp [shoelace,det,mul_comm]
    | cons y ys ih =>
      obtain ⟨hx,_,rest⟩ := a
      have hz : orient x y p=0 := by_contra fun hn => bad ⟨x,hx,y,rest.first,p,hp,hn⟩
      rw [shoelace,ih _ rest]
      simp only [orient,det,Complex.sub_im,Complex.sub_re] at hz ⊢
      linarith
  rw [aux _ _ o] at h
  simp [det,mul_comm] at h

theorem Outline.compare {l : List ℂ} (o : Outline S p l p) (h : 0 < shoelace p l/2)
    (hs : separated S) (hn : 2 ≤ S.card) :
    objective S ≤ shoelace p l/2 + perimeter (steps p l) + π := by
  obtain ⟨w,hw,sub,cost⟩ := o.expand
  have hne : w ≠ [] := by
    rintro rfl
    have hh : 0 ≤ perimeter (steps p l) := List.sum_nonneg (by
      intro x hx
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact norm_nonneg _)
    simp only [total,List.map_nil,List.sum_nil] at cost
    linarith
  rw [← cost]
  exact (o.wide h).upper hs hn ⟨p,hw⟩ sub hne

end GroemerDisks.Plane.Net
end

