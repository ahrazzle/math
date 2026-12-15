module
public import GroemerDisks.Envelope
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

variable {x a b c : ℂ}
def corners3 (p q r : ℂ) : Set ℂ := {p,q,r}

def covers (p q r x : ℂ) : Prop :=
  0 ≤ orient p q x ∧ 0 ≤ orient q r x ∧ 0 ≤ orient r p x

theorem covers.cycle (hx : covers p q r x) : covers q r p x := ⟨hx.2.1,hx.2.2,hx.1⟩

theorem covers.of_hull (f : Cell S h p q r) (hx : x ∈ convexHull ℝ (corners3 p q r)) :
    covers p q r x := by
  have ht (a b : ℂ) (h1 : 0 ≤ orient a b p) (h2 : 0 ≤ orient a b q) (h3 : 0 ≤ orient a b r) :
      0 ≤ orient a b x := by
    have hu : x ∈ convexHull ℝ (↑({p,q,r} : Finset ℂ) : Set ℂ) := by simpa [corners3] using hx
    have hl := hull_left (p:=b) (q:=a) (fun y hy => by
      rw [reverse]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl|rfl <;> linarith) hu
    rw [reverse] at hl
    linarith
  have h1 (y z : ℂ) : 0 ≤ orient y z y := by simp [orient,det]
  have h2 (y z : ℂ) : 0 ≤ orient y z z := by simp [orient,det,mul_comm]
  exact ⟨ht p q (h1 _ _) (h2 _ _) f.pos.le,
    ht q r (by rw [rotate];exact f.pos.le) (h1 _ _) (h2 _ _),
    ht r p (h2 _ _) (by rw [rotate,rotate];exact f.pos.le) (h1 _ _)⟩

theorem mix_three {U : Set ℂ} {u v w : ℝ} (h1 : 0 ≤ u) (h2 : 0 ≤ v)
    (h3 : 0 ≤ w) (hs : u+v+w=1)
    (hp : 0 < u → p ∈ U) (hq : 0 < v → q ∈ U) (hr : 0 < w → r ∈ U) :
    u • p + v • q + w • r ∈ convexHull ℝ U := by
  have h0 : U.Nonempty := by
    rcases lt_or_ge 0 u with hu|hu
    · exact ⟨p,hp hu⟩
    rcases lt_or_ge 0 v with hv|hv
    · exact ⟨q,hq hv⟩
    exact ⟨r,hr (by linarith)⟩
  have fix (t : ℝ) (z : ℂ) (ht : 0 ≤ t) (hz : 0 < t → z ∈ U) :
      ∃ y ∈ U, t • z = t • y := by
    rcases ht.eq_or_lt with e|e
    · obtain ⟨y,hy⟩ := h0
      exact ⟨y,hy,by simp [← e]⟩
    exact ⟨z,hz e,rfl⟩
  obtain ⟨i,hi,ei⟩ := fix u p h1 hp
  obtain ⟨j,hj,ej⟩ := fix v q h2 hq
  obtain ⟨k,hk,ek⟩ := fix w r h3 hr
  rw [ei,ej,ek]
  have he := (convex_convexHull ℝ U).sum_mem (t:=Finset.univ)
    (w:=![u,v,w]) (z:=![i,j,k]) (by
      intro d _
      fin_cases d
      · exact h1
      · exact h2
      exact h3) (by simpa [Fin.sum_univ_succ,add_assoc] using hs)
    (by
      intro d _
      apply subset_convexHull
      fin_cases d
      · exact hi
      · exact hj
      exact hk)
  simpa [Fin.sum_univ_succ,add_assoc] using he

theorem covers.convex {U : Set ℂ} (f : Cell S h p q r) (hx : covers p q r x)
    (hp : 0 < orient q r x → p ∈ U) (hq : 0 < orient r p x → q ∈ U)
    (hr : 0 < orient p q x → r ∈ U) : x ∈ convexHull ℝ U := by
  have hz := f.pos
  have ht : orient q r x + orient r p x + orient p q x = orient p q r := by
    simp only [orient,det,Complex.sub_re,Complex.sub_im]; ring
  have hm := mix_three (div_nonneg hx.2.1 hz.le) (div_nonneg hx.2.2 hz.le)
    (div_nonneg hx.1 hz.le) (by rw [← add_div,← add_div,ht,div_self hz.ne'])
    (fun t => hp ((div_pos_iff_of_pos_right hz).mp t))
    (fun t => hq ((div_pos_iff_of_pos_right hz).mp t))
    (fun t => hr ((div_pos_iff_of_pos_right hz).mp t))
  convert hm using 1
  apply Complex.ext <;> simp <;> field_simp <;>
    simp only [orient,det,Complex.sub_re,Complex.sub_im] <;> ring

end GroemerDisks.Plane.Net
end

