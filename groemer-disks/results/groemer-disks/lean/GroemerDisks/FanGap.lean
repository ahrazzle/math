module
public import GroemerDisks.RestrictPatch
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

/-- A ray from a site supports at most one regular edge. -/
theorem opposite_line {x : ℂ} (g : Regular S h) (e : Link S h p q) (f : Link S h p x)
    (hne : x ≠ q) (hz : orient p q x=0) : dot (q-p) (x-p) ≤ 0 := by
  by_contra! hp
  have hh : 0 < dot (x-p) (q-p) := by unfold dot at hp ⊢; linarith
  have hz' : orient p x q=0 := by unfold orient det at hz ⊢; linarith
  have ha := (e.short g x f.right hz).resolve_left hp.not_ge
  have hb := (f.short g q e.right hz').resolve_left hh.not_ge
  have hd := len_pos hne
  simp only [dot,Complex.sub_re,Complex.sub_im] at ha hb hd
  linarith

def level (p q x : ℂ) : ℕ :=
  if 0 < orient p q x then 0 else if orient p q x=0 then 1 else 2

def slope (p q x : ℂ) := -dot (q-p) (x-p) / orient p q x

theorem sector_order {x y : ℂ} (g : Regular S h) (e : Link S h p q)
    (f : Cell S h p x y) (hx : x ≠ q) (hy : y ≠ q) :
    level p q x < level p q y ∨
      (level p q x = level p q y ∧ slope p q x < slope p q y) := by
  have h0 : 0 < dot (q-p) (x-p)*orient p q y - dot (q-p) (y-p)*orient p q x := by
    convert mul_pos (len_pos e.ne) f.pos using 1
    simp only [dot,orient,det]; ring
  have hn : orient p q x < 0 → 0 < orient p q y → False := by
    intro h k
    apply f.no_skip g e _ k
    unfold orient det at h ⊢; linarith
  have h1 (h : orient p q x=0) : orient p q y < 0 := by
    rw [h,mul_zero,sub_zero] at h0
    exact neg_of_mul_pos_right h0 (opposite_line g e f.edge hx h)
  have h2 (h : orient p q y=0) : 0 < orient p q x := by
    rw [h,mul_zero,zero_sub,neg_pos] at h0
    exact pos_of_mul_neg_right h0 (opposite_line g e f.cycle.cycle.edge.symm hy h)
  rcases lt_trichotomy 0 (orient p q x) with a|a|a
  · by_cases b : 0 < orient p q y
    · right
      simp only [level,a,b,ite_true,true_and,slope,div_lt_div_iff₀ a b]
      linarith
    left; unfold level; split_ifs <;> omega
  · have b := h1 a.symm
    left
    simp [level,a.symm,b.not_gt,b.ne]
  have b : orient p q y < 0 := lt_of_le_of_ne (le_of_not_gt (hn a))
    (fun h => a.not_gt (h2 h))
  right
  simp only [level,not_lt.mpr a.le,not_lt.mpr b.le,a.ne,b.ne,ite_false,true_and,slope]
  rw [← neg_div_neg_eq,← neg_div_neg_eq (a:=-dot (q-p) (y-p)),
    div_lt_div_iff₀ (neg_pos.mpr a) (neg_pos.mpr b)]
  linarith

theorem arc_side {x y : ℂ} (g : Regular S h) (f : Cell S h p x y)
    (hx : (p,x) ∈ arcs ts) : (y,p) ∈ arcs ts := (arc_next g f hx).2

/-- If the triangles at p miss even one possible link, a nonempty fan
has a first ray with no preceding triangle. -/
theorem fan_gap (g : Regular S h) (e : Link S h p q)
    (he : (p,q) ∉ arcs ts) (ht : ∃ x, (p,x) ∈ arcs ts) :
    ∃ y, (y,p) ∈ arcs ts ∧ (p,y) ∉ arcs ts := by
  let X := S.filter fun x => (p,x) ∈ arcs ts
  have mem {x : ℂ} : x ∈ X ↔ (p,x) ∈ arcs ts := by
    refine ⟨fun hh => (mem_filter.mp hh).2,?_⟩
    intro h
    obtain ⟨_,f,_⟩ := arc_info h
    exact mem_filter.mpr ⟨f.second,h⟩
  obtain ⟨x,hx⟩ := ht
  obtain ⟨z,hz,hm⟩ := X.exists_max_image (level p q) ⟨x,mem.mpr hx⟩
  let Y := X.filter fun y => level p q y=level p q z
  obtain ⟨a,ha,hs⟩ := Y.exists_max_image (slope p q) ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨ha,hz'⟩ := mem_filter.mp ha
  obtain ⟨y,f,_,hr⟩ := arc_info (mem.mp ha)
  refine ⟨y,hr,?_⟩
  intro hy
  have na : a ≠ q := fun eq => he (eq ▸ mem.mp ha)
  have ny : y ≠ q := fun eq => he (eq ▸ hy)
  rcases sector_order g e f na ny with l|⟨le,lt⟩
  · exact l.not_ge (hz'.symm ▸ hm y (mem.mpr hy))
  exact lt.not_ge (hs y (mem_filter.mpr ⟨mem.mpr hy,le.symm.trans hz'⟩))

end GroemerDisks.Plane.Net
end

