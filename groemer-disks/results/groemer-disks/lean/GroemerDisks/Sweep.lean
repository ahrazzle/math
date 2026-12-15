module
public import GroemerDisks.Balance
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {x d : ℂ}

def Generic (S : Finset ℂ) (d : ℂ) :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dot d p ≠ dot d q

theorem direction (S : Finset ℂ) : ∃ d, Generic S d := by
  obtain ⟨t,ht⟩ := ((S ×ˢ S).image fun e =>
    (e.2.re - e.1.re)/(e.1.im-e.2.im)).exists_notMem
  refine ⟨⟨1,t⟩,?_⟩
  intro p hp q hq hn he
  simp only [dot,one_mul] at he
  by_cases hi : p.im=q.im
  · rw [hi] at he
    exact hn (Complex.ext (by linarith) hi)
  exact ht (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,
    (div_eq_iff (sub_ne_zero.mpr hi)).mpr (by dsimp; linarith)⟩)

theorem diff_dot (d p q : ℂ) : dot d (q-p) = dot d q - dot d p := by
  simp only [dot,Complex.sub_re,Complex.sub_im]; ring

theorem Cell.no_skip (g : Regular S h) (f : Cell S h p q r) (e : Link S h p x)
    (hx : 0 < orient p q x) (hy : 0 < orient p x r) : False := by
  have xq : x ≠ q := by rintro rfl; simp [orient,det,mul_comm] at hx
  have xr : x ≠ r := by rintro rfl; simp [orient,det,mul_comm] at hy
  have hn := g.generic _ f.first _ f.second _ f.third _ e.right f.pos e.ne.symm xq xr
  obtain ⟨c,hc,hx0⟩ := e.witness
  apply hn
  refine le_antisymm ?_ (f.gap_nonneg e.right)
  rw [gap_slack _ _ _ _ _ c,hx0]
  linarith [mul_nonneg hy.le (hc _ f.second),mul_nonneg hx.le (hc _ f.third)]

/-- Among the links leaving a site towards higher sites, the last one
counterclockwise cannot begin a face having that site as its minimum. -/
structure Last (S : Finset ℂ) (h : Height) (d p q : ℂ) : Prop where
  link : Link S h p q
  up : dot d p < dot d q
  final : ∀ x, Link S h p x → dot d p < dot d x → orient p q x ≤ 0

theorem last_exists (g : Regular S h) (hp : p ∈ S) (hd : ∃ x ∈ S, dot d p < dot d x) :
    ∃ q, Last S h d p q := by
  classical
  let A := S.filter fun y => Link S h p y ∧ dot d p < dot d y
  have hn : A.Nonempty := by
    obtain ⟨x,hx,hup⟩ := hd
    obtain ⟨y,hy,hu⟩ := g.ascend hp d ⟨x,hx,by rw [diff_dot]; exact sub_pos.mpr hup⟩
    rw [diff_dot] at hu
    exact ⟨y,mem_filter.mpr ⟨hy.right,hy,sub_pos.mp hu⟩⟩
  obtain ⟨q,hq,hm⟩ := A.exists_max_image
    (fun x => det d (x-p) / dot d (x-p)) hn
  obtain ⟨_,eq,qu⟩ := mem_filter.mp hq
  refine ⟨q,eq,qu,?_⟩
  intro x ex xu
  have hq0 : 0 < dot d (q-p) := by rw [diff_dot]; exact sub_pos.mpr qu
  have hx0 : 0 < dot d (x-p) := by rw [diff_dot]; exact sub_pos.mpr xu
  have le := (div_le_div_iff₀ hx0 hq0).mp (hm x (mem_filter.mpr ⟨ex.right,ex,xu⟩))
  have dd : 0 < dot d d := by
    rw [dot_norm]
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    rintro rfl
    simp [dot] at hq0
  apply nonpos_of_mul_nonpos_right _ dd
  simp only [dot,det,orient] at le ⊢
  linarith

theorem Last.unique (g : Regular S h) (a : Last S h d p q) (b : Last S h d p x) :
    q=x := by
  have o := a.final x b.link b.up
  have o' := b.final q a.link a.up
  have line : orient p q x = 0 := by
    simp only [orient,det] at *
    linarith
  have line' : orient p x q = 0 := by
    simp only [orient,det] at line ⊢
    linarith
  have hq : 0 < dot d (q-p) := by rw [diff_dot]; exact sub_pos.mpr a.up
  have hx : 0 < dot d (x-p) := by rw [diff_dot]; exact sub_pos.mpr b.up
  have pos : 0 < dot (q-p) (x-p) := by
    apply pos_of_mul_pos_right _ hq.le
    have he := mul_pos (len_pos a.link.ne) hx
    simp only [dot,orient,det] at line he ⊢
    have eq : dot (q-p) (q-p) * dot d (x-p) = dot d (q-p) * dot (q-p) (x-p) := by
      simp only [dot]
      linear_combination ((q-p).re*d.im-(q-p).im*d.re)*line
    unfold dot at eq
    linarith
  have pos' : 0 < dot (x-p) (q-p) := by unfold dot at *; linarith
  have he := (a.link.short g x b.link.right line).resolve_left pos.not_ge
  have he' := (b.link.short g q a.link.right line').resolve_left pos'.not_ge
  by_contra ne
  have hn := len_pos ne
  simp only [dot,Complex.sub_re,Complex.sub_im] at hn he he'
  linarith

def Lead (S : Finset ℂ) (h : Height) (d p q : ℂ) :=
  dot d p < dot d q ∧ ∃ r, Cell S h p q r ∧ dot d p < dot d r

theorem Last.unused (a : Last S h d p q) : ¬Lead S h d p q := by
  rintro ⟨_,r,f,hr⟩
  exact f.pos.not_ge (a.final _ f.cycle.cycle.edge.symm hr)

theorem lead_or_last (g : Regular S h) (e : Link S h p q) (hu : dot d p < dot d q) :
    Lead S h d p q ∨ Last S h d p q := by
  by_cases hh : ∃ x, Link S h p x ∧ dot d p < dot d x ∧ 0 < orient p q x
  · obtain ⟨x,ex,hx,ho⟩ := hh
    obtain ⟨r,f⟩ := e.fill ⟨_,ex.right,ho⟩
    refine .inl ⟨hu,r,f,?_⟩
    by_contra! hr
    apply f.no_skip g ex ho
    have he : orient p x r * dot d (q-p) =
        orient p q r * dot d (x-p) - orient p q x * dot d (r-p) := by
      simp only [orient,det,dot]; ring
    rw [diff_dot,diff_dot,diff_dot] at he
    apply pos_of_mul_pos_left _ (sub_nonneg.mpr hu.le)
    rw [he]
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos ho.le (sub_nonpos.mpr hr)).trans_lt
      (mul_pos f.pos (sub_pos.mpr hx)))
  exact .inr ⟨e,hu,fun x ex hx => le_of_not_gt fun o => hh ⟨x,ex,hx,o⟩⟩

end GroemerDisks.Plane.Net
end

