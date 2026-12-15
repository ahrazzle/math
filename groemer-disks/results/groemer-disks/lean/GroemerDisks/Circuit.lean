module
public import GroemerDisks.Subdivision
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Wide (S : Finset ℂ) := ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, orient a b c ≠ 0

theorem Wide.unique (hw : Wide S) (h1 : (p,q) ∈ rim S) (h2 : (p,r) ∈ rim S) : q=r := by
  by_contra ne
  obtain ⟨_,g⟩ := regular_exists S
  have a := mem_rim.mp h1
  have b := mem_rim.mp h2
  have h0 : orient p q r = 0 := by
    have hu := a.side r b.right
    have hv := b.side q a.right
    simp only [orient,det] at hu hv ⊢
    linarith
  have hd := opposite_line g (a.link g) (b.link g) (Ne.symm ne) h0
  have hn := len_pos a.ne
  have hp := len_pos b.ne
  have hn' : dot (q-p) (r-p)<0 := by
    rcases hd.eq_or_lt with eq|eq
    · have hh : dot (q-p) (q-p)*dot (r-p) (r-p) =
          dot (q-p) (r-p)^2 + orient p q r ^ 2 := by unfold dot orient det; ring
      rw [eq,h0] at hh
      linarith [mul_pos hn hp]
    exact eq
  have line (x) (hx : x ∈ S) : orient p q x=0 := by
    have he : dot (q-p) (q-p)*orient p r x = dot (q-p) (r-p)*orient p q x -
        dot (q-p) (x-p)*orient p q r := by unfold dot orient det; ring
    rw [h0,mul_zero,sub_zero] at he
    rcases (a.side x hx).eq_or_lt with h|h
    · exact h.symm
    linarith [mul_neg_of_neg_of_pos hn' h,mul_nonneg hn.le (b.side _ hx)]
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := hw
  exact he (line_zero a.ne (line _ hx) (line _ hy) (line _ hz))

theorem Tour.successor (t : Tour w) (he : (p,q) ∈ w) : ∃ r, (q,r) ∈ w := by
  obtain ⟨x,y,rfl⟩ := List.mem_iff_append.mp he
  have ht : Tour ((p,q)::(y++x)) := t.cycle
  have perm : (x++(p,q)::y).Perm ((p,q)::(y++x)) :=
    List.perm_middle.trans (.cons _ List.perm_append_comm)
  rw [tour_cons] at ht
  generalize y++x=l at ht perm
  cases l with
  | nil =>
    change q=p at ht
    exact ⟨q,perm.mem_iff.mpr (by simp [ht])⟩
  | cons e l =>
    have hp : q=e.1 := ht.1
    exact ⟨e.2,perm.mem_iff.mpr (by simp [hp])⟩

theorem Wide.follows (hw : Wide S) (t : Tour w) (sub : w ⊆ rim S)
    (ht : Route p v r) (hv : v ⊆ rim S) (he : (q,p) ∈ w) : v ⊆ w := by
  induction v generalizing p q with
  | nil => simp
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨hp,hb⟩ := ht
    change p=a at hp
    subst a
    obtain ⟨z,hz⟩ := t.successor he
    have eq := hw.unique (sub hz) (hv (List.mem_cons_self ..))
    subst z
    exact List.cons_subset.mpr ⟨hz,ih hb (List.cons_subset.mp hv).2 hz⟩

theorem Wide.cover (hw : Wide S) (t : Tour w) (sub : w ⊆ rim S) (hne : w ≠ [])
    (t' : Tour v) (hp : v.Perm (rim S)) : rim S ⊆ w := by
  obtain ⟨⟨p,q⟩,he⟩ := List.exists_mem_of_ne_nil w hne
  obtain ⟨s,l,eq⟩ := List.mem_iff_append.mp (hp.mem_iff.mpr (sub he))
  rw [eq] at hp t'
  have perm : ((p,q)::(l++s)).Perm (rim S) :=
    (List.perm_append_comm (l₁:=s) (l₂:=(p,q)::l)).symm.trans hp
  have hh : Tour ((p,q)::(l++s)) := t'.cycle
  exact fun _ h => List.cons_subset.mpr ⟨he,hw.follows t sub (tour_cons.mp hh)
    (List.cons_subset.mp perm.subset).2 he⟩ (perm.mem_iff.mpr h)

def localFee (x : ℂ) (e : Arc) := orient e.1 e.2 x / 2 + ‖vec e‖

theorem local_total (x : ℂ) (ht : Tour w) : (w.map (localFee x)).sum = total w := by
  obtain ⟨p,hp⟩ := ht
  suffices aux : ∀ (l : List Arc) (a b : ℂ), Route a l b →
      (l.map (localFee x)).sum = total l + (det b x - det a x)/2 by
    simpa using aux _ _ _ hp
  intro l
  induction l with
  | nil =>
    intro a b hab
    change a=b at hab
    simp [total,hab]
  | cons e l ih =>
    intro a b hab
    obtain ⟨ha,hl⟩ := hab
    rw [ha,List.map_cons,List.sum_cons,ih _ _ hl]
    simp only [total,fee,localFee,cross,orient,det,Complex.sub_re,Complex.sub_im,
      List.map_cons,List.sum_cons]
    ring

theorem Wide.upper (hw : Wide S) (hs : separated S) (hn : 2 ≤ S.card) (ht : Tour w)
    (sub : w ⊆ rim S) (hne : w ≠ []) : objective S ≤ total w + π := by
  obtain ⟨h,g⟩ := regular_exists S
  obtain ⟨_,c⟩ := panels_exist g hs
  obtain ⟨v,hp,_,t⟩ := sorted_walk g c hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨l,hl,hh⟩ := List.subperm_iff.mp ((rim_simple S).subperm (hw.cover ht sub hne t hp))
  have hv := local_total x t
  rw [(hp.map _).sum_eq,total,(hp.map _).sum_eq] at hv
  rw [total_rim,← local_total x ht,← (hl.map _).sum_eq,add_le_add_iff_right]
  unfold total; rw [← hv]
  apply (hh.map (localFee x)).sum_le_sum
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  exact add_nonneg (div_nonneg ((edge_data (sub (hl.mem_iff.mp he))).side _ hx)
    (by norm_num)) (norm_nonneg _)

end GroemerDisks.Plane.Net
end

