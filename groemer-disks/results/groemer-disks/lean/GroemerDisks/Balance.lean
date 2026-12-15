module
public import GroemerDisks.Rim
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

/-- Interior sides from the panels and exterior sides from the hull. -/
def pool (ts : List (Panel S h)) := arcs ts ++ (rim S).map Prod.swap

variable {ts : List (Panel S h)}

theorem Complete.arc (c : Complete ts) : (p,q) ∈ arcs ts ↔ ∃ r, Cell S h p q r := by
  constructor
  · intro e
    obtain ⟨r,f,_⟩ := arc_info e
    exact ⟨r,f⟩
  rintro ⟨r,f⟩
  exact c.cover f

theorem mem_flip (l : List Arc) : (p,q) ∈ l.map Prod.swap ↔ (q,p) ∈ l := by
  constructor
  · intro a
    obtain ⟨e,he,eq⟩ := List.mem_map.mp a
    rw [show (q,p)=e by rw [← Prod.swap_swap e,eq]; rfl]
    exact he
  intro a
  exact List.mem_map.mpr ⟨(q,p),a,rfl⟩

theorem Complete.pool_iff (g : Regular S h) (c : Complete ts) :
    (p,q) ∈ pool ts ↔ Link S h p q := by
  rw [pool,List.mem_append,mem_flip,rim_iff g,c.arc]
  constructor
  · rintro (⟨r,f⟩|⟨e,_⟩)
    · exact f.edge
    exact e.symm
  intro e
  exact or_iff_not_imp_left.mpr (fun f => ⟨e.symm,f⟩)

theorem Complete.simple (g : Regular S h) (c : Complete ts) : (pool ts).Nodup := by
  rw [pool,List.nodup_append]
  refine ⟨c.unique,(rim_simple S).map Prod.swap_injective,?_⟩
  rintro ⟨p,q⟩ ha _ hb rfl
  exact ((rim_iff g).mp ((mem_flip _).mp hb)).2 (c.arc.mp ha)

theorem Complete.flip (g : Regular S h) (c : Complete ts) :
    (pool ts).Perm ((pool ts).map Prod.swap) := by
  apply (List.perm_ext_iff_of_nodup (c.simple g)
    ((c.simple g).map Prod.swap_injective)).mpr
  rintro ⟨p,q⟩
  rw [mem_flip,c.pool_iff g,c.pool_iff g]
  exact ⟨Link.symm,Link.symm⟩

theorem arc_length (l : List (Panel S h)) : (arcs l).length = 3*l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [arcs_cons,List.length_append,ih]
    simp [Panel.arcs]; omega

theorem pool_length (ts : List (Panel S h)) :
    (pool ts).length = 3*ts.length + (rim S).length := by
  rw [pool,List.length_append,arc_length,List.length_map]

def surface (ts : List (Panel S h)) := (ts.map fun a => a.t.face.area).sum
def hullArea (S : Finset ℂ) := ((rim S).map cross).sum / 2
def hullLength (S : Finset ℂ) := perimeter ((rim S).map vec)

theorem internal_area (ts : List (Panel S h)) :
    ((arcs ts).map cross).sum = 2 * surface ts := by
  induction ts with
  | nil => simp [surface,arcs]
  | cons a ts ih =>
    rw [arcs_cons,List.map_append,List.sum_append,ih]
    simp only [Panel.arcs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      surface,Tri.area,a.ueq,a.veq,cross,det,Complex.sub_re,Complex.sub_im]
    ring

theorem flip_cross (l : List Arc) :
    ((l.map Prod.swap).map cross).sum = -(l.map cross).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons,List.sum_cons,ih,cross,Prod.fst_swap,Prod.snd_swap,det]
    ring

/-- The sum of determinants of the supporting segments is independent
of the chosen generic lifting. All inner edges cancel exactly. -/
theorem Complete.area (g : Regular S h) (c : Complete ts) : hullArea S = surface ts := by
  have he := ((c.flip g).map cross).sum_eq
  rw [flip_cross,pool,List.map_append,List.sum_append,internal_area,flip_cross] at he
  unfold hullArea
  linarith

end GroemerDisks.Plane.Net
end

