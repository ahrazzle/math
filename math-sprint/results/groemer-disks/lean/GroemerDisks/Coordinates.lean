module
public import GroemerDisks.Census

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Euclidean boundary theorem. The input is a sorted list of actual
complex edge vectors, a cutting history, and a triangulation with locally
empty circumdisks and a census of fans. The objective is computed from
the outer word. -/

structure Drawing (n : ℕ) (w : List ℂ) where
  kept : List Tri
  cut : List Tri
  out : List ℂ
  edges : ℕ
  sorted : Sorted w
  history : Snip w cut out
  joined : Assembly kept out
  circles : LocalTest kept
  rings : Rings n out.length edges (kept.map Tri.face) true

def unitTriangle (a : Tri) := ‖a.u‖=2 ∧ ‖a.v‖=2 ∧ ‖a.w‖=2
def cost (w : List ℂ) := twice w/2 + perimeter w

namespace Drawing
variable {n : ℕ} {w : List ℂ} (d : Drawing n w)

/-- In a realization the untrimmed triangles are all equilateral with
edge length two. The perimeter condition covers a collinear chain too. -/
def optimal (p : ℕ) := d.cut=[] ∧ w.length=p ∧ perimeter w=2*(p:ℝ) ∧
  ∀ t ∈ d.kept, unitTriangle t

theorem closed (d : Drawing n w) : w.sum=0 :=
  (d.history.account d.joined.area.1).1.trans d.joined.area.1

theorem same_length {u v} (h : Snip u [] v) : u.length=v.length := by
  generalize hs : ([] : List Tri)=ts at h
  induction h with
  | done => rfl
  | rotate _ ih => specialize ih hs; simp at ih ⊢; omega
  | pop => contradiction

theorem toMesh :
    ∃ m : Mesh n, m.A=twice w/2 ∧ m.P=perimeter w ∧
      (∀ p, m.Sharp p ↔ d.optimal p) := by
  have he := d.history.lifted d.sorted.lifted
  rw [List.append_nil] at he
  obtain ⟨r,l,hf,hc⟩ := he
  have hp := rehead d.joined.toPaved (edge_all _) hf
  have hl := hf.length_eq
  obtain ⟨_,heul,k,hk⟩ := d.rings.data
  have hm : faces (d.kept.map Tri.tile)=d.kept.map Tri.face := by
    simp [faces,Function.comp_def,Tri.tile]
  have hg := d.circles.paired
  rw [hl,← hm] at hk
  rw [← hm] at hg
  specialize heul rfl
  rw [List.length_map,hl] at heul
  let m : Mesh n := ⟨d.kept.map Tri.tile,d.cut.reverse.map Tri.face,r,l,k,
    hp,hc,hg,hk,by rw [List.length_map]; exact heul⟩
  have aeq : m.A=twice w/2 := by
    have ha := (d.history.account d.joined.area.1).2.1
    rw [d.joined.area.2] at ha
    change areaSum (faces (d.kept.map Tri.tile)) +
      areaSum (d.cut.reverse.map Tri.face) = _
    rw [hm,List.map_reverse]
    simp only [areas,areaSum,List.map_reverse,List.sum_reverse] at ha ⊢
    linarith
  have peq : m.P=perimeter w := by
    change border (r::l) - stretchSum (d.cut.reverse.map Tri.face)=_
    rw [lengths_agree hf,(d.history.account d.joined.area.1).2.2]
    simp [stretchSum]
  have hh : (∀ f ∈ faces (d.kept.map Tri.tile), f.Equi) ↔
      ∀ t ∈ d.kept, unitTriangle t := by
    rw [hm]
    constructor
    · exact fun h t ht => t.sharp.mp (h t.face (List.mem_map_of_mem ht))
    intro h f hf'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf'
    exact t.sharp.mpr (h t ht)
  have hc0 : m.removed=[] ↔ d.cut=[] := by simp [m]
  have hb : d.cut=[] → m.b=w.length := by
    intro h
    have hs := d.history
    rw [h] at hs
    exact hl.symm.trans (same_length hs).symm
  refine ⟨m,aeq,peq,fun p => ?_⟩
  rw [Mesh.Sharp,peq,hc0,optimal]
  constructor
  · rintro ⟨hx,hy,hp,ht⟩
    exact ⟨hy,(hb hy).symm.trans hx,hp,hh.mp ht⟩
  rintro ⟨hy,hx,hp,ht⟩
  exact ⟨(hb hy).trans hx,hy,hp,hh.mpr ht⟩

theorem bound (hn : 2 ≤ n) (d : Drawing n w) :
    candidate n (bestSteps n) ≤ cost w ∧
    (cost w=candidate n (bestSteps n) ↔ d.optimal (bestSteps n)) := by
  obtain ⟨m,ha,hp,hs⟩ := d.toMesh
  have h := certificate_theorem hn m
  rw [ha,hp,hs] at h
  exact h

end Drawing

/-- Without a term for a center-hull area or perimeter as input, the
conclusion evaluates the cyclic polygon by its actual coordinates. -/
theorem coordinates {n : ℕ} (hn : 2 ≤ n) (z : ℂ) (zs : List ℂ)
    (d : Drawing n (steps z zs)) :
    candidate n (bestSteps n)+π ≤ shoelace z zs/2 + perimeter (steps z zs)+π ∧
    (shoelace z zs/2 + perimeter (steps z zs)+π = candidate n (bestSteps n)+π ↔
      d.optimal (bestSteps n)) := by
  rw [shoelace_closed d.closed,add_le_add_iff_right,add_left_inj]
  exact d.bound hn

theorem coordinates_121 (z : ℂ) (zs : List ℂ) (d : Drawing 121 (steps z zs)) :
    74+203*√3+π ≤ shoelace z zs/2 + perimeter (steps z zs)+π ∧
    (shoelace z zs/2 + perimeter (steps z zs)+π = 74+203*√3+π ↔ d.optimal 37) := by
  obtain ⟨m,ha,hp,hs⟩ := d.toMesh
  have h := exceptional_121 m
  rw [ha,hp,hs] at h
  rw [shoelace_closed d.closed]
  exact h

end GroemerDisks.Plane
end

