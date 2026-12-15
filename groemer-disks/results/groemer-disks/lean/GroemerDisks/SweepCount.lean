module
public import GroemerDisks.Sweep
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}

variable {d : ℂ} {ts : List (Panel S h)}

theorem Panel.one (g : Regular S h) (u : Generic S d) (a : Panel S h) :
    ∃ e ∈ a.arcs, Lead S h d e.1 e.2 ∧
      ∀ f ∈ a.arcs, Lead S h d f.1 f.2 → f=e := by
  have hp := u _ a.cell.first _ a.cell.second a.cell.edge.ne
  have hq := u _ a.cell.second _ a.cell.third a.cell.cycle.edge.ne
  have hr := u _ a.cell.third _ a.cell.first a.cell.cycle.cycle.edge.ne
  have test {x y z : ℂ} (f : Cell S h x y z) :
      Lead S h d x y ↔ dot d x < dot d y ∧ dot d x < dot d z := by
    constructor
    · rintro ⟨hxy,w,b,hw⟩
      rw [f.unique g b]
      exact ⟨hxy,hw⟩
    exact fun h => ⟨h.1,z,f,h.2⟩
  have ex : (dot d a.p < dot d a.q ∧ dot d a.p < dot d a.r) ∨
      (dot d a.q < dot d a.r ∧ dot d a.q < dot d a.p) ∨
      (dot d a.r < dot d a.p ∧ dot d a.r < dot d a.q) := by grind
  rcases ex with ex|ex|ex
  · refine ⟨(a.p,a.q),by simp [arcs],(test a.cell).mpr ex,?_⟩
    simp only [arcs,List.forall_mem_cons,test a.cell,test a.cell.cycle,
      test a.cell.cycle.cycle]; grind
  · refine ⟨(a.q,a.r),by simp [arcs],(test a.cell.cycle).mpr ex,?_⟩
    simp only [arcs,List.forall_mem_cons,test a.cell,test a.cell.cycle,
      test a.cell.cycle.cycle]; grind
  · refine ⟨(a.r,a.p),by simp [arcs],(test a.cell.cycle.cycle).mpr ex,?_⟩
    simp only [arcs,List.forall_mem_cons,test a.cell,test a.cell.cycle,
      test a.cell.cycle.cycle]; grind

theorem leaders (g : Regular S h) (u : Generic S d) (n : (arcs ts).Nodup) :
    ∃ l : List Arc, l.Nodup ∧ l.length=ts.length ∧
      ∀ e, e ∈ l ↔ e ∈ arcs ts ∧ Lead S h d e.1 e.2 := by
  induction ts with
  | nil => exact ⟨[],by simp [arcs]⟩
  | cons a ts ih =>
    rw [arcs_cons,List.nodup_append] at n
    obtain ⟨e,he,hu,hw⟩ := a.one g u
    obtain ⟨l,hn,hl,hh⟩ := ih n.2.1
    refine ⟨e::l,List.nodup_cons.mpr ⟨?_,hn⟩,by simp [hl],?_⟩
    · intro ht
      exact n.2.2 e he e ((hh e).mp ht).1 rfl
    intro b
    rw [List.mem_cons,arcs_cons,List.mem_append,hh]
    constructor
    · rintro (rfl|⟨hb,hb'⟩)
      · exact ⟨.inl he,hu⟩
      exact ⟨.inr hb,hb'⟩
    rintro ⟨ha|ha,hb⟩
    · exact .inl (hw _ ha hb)
    exact .inr ⟨ha,hb⟩

theorem spares (g : Regular S h) (u : Generic S d) (hs : S.Nonempty) :
    ∃ l : List Arc, l.Nodup ∧ l.length + 1 = S.card ∧
      ∀ e, e ∈ l ↔ Last S h d e.1 e.2 := by
  classical
  obtain ⟨m,hm,hmax⟩ := S.exists_max_image (dot d) hs
  have aux : ∀ x, ∃ y, x ∈ S.erase m → Last S h d x y := by
    intro x
    by_cases hx : x ∈ S.erase m
    · obtain ⟨hne,hx⟩ := mem_erase.mp hx
      obtain ⟨y,hy⟩ := last_exists g hx ⟨m,hm,lt_of_le_of_ne (hmax x hx) (u _ hx _ hm hne)⟩
      exact ⟨y,fun _ => hy⟩
    exact ⟨m,fun h => False.elim (hx h)⟩
  choose f hf using aux
  refine ⟨(S.erase m).toList.map fun x => (x,f x),
    (nodup_toList _).map (fun x y eq => congrArg Prod.fst eq),?_,?_⟩
  · rw [List.length_map,length_toList,card_erase_add_one hm]
  rintro ⟨p,q⟩
  constructor
  · intro a
    obtain ⟨x,hx,e⟩ := List.mem_map.mp a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact hf _ (mem_toList.mp hx)
  intro a
  have hne : p ≠ m := by
    rintro rfl
    exact a.up.not_ge (hmax _ a.link.right)
  have he := mem_erase.mpr ⟨hne,a.link.left⟩
  exact List.mem_map.mpr ⟨p,mem_toList.mpr he,Prod.ext rfl ((hf p he).unique g a)⟩

theorem Complete.rising (g : Regular S h) (c : Complete ts) (u : Generic S d)
    (hs : S.Nonempty) :
    ∃ l : List Arc, l.Nodup ∧ l.length+1 = ts.length+S.card ∧
      ∀ p q, (p,q) ∈ l ↔ Link S h p q ∧ dot d p < dot d q := by
  obtain ⟨l,hl,nl,ml⟩ := leaders g u c.unique
  obtain ⟨k,hk,nk,mk⟩ := spares g u hs
  refine ⟨l++k,List.nodup_append.mpr ⟨hl,hk,?_⟩,by rw [List.length_append]; omega,?_⟩
  · rintro e he _ he' rfl
    exact ((mk e).mp he').unused ((ml e).mp he).2
  intro p q
  rw [List.mem_append,ml,mk]
  constructor
  · rintro (⟨_,hu,r,f,_⟩|a)
    · exact ⟨f.edge,hu⟩
    exact ⟨a.link,a.up⟩
  rintro ⟨a,hu⟩
  rcases lead_or_last g a hu with b|b
  · obtain ⟨r,f,_⟩ := b.2
    exact .inl ⟨c.cover f,b⟩
  exact .inr b

/-- Euler's identity for the constructed triangulation, including a collinear chain.
In a generic direction every ascending edge either begins one triangle at
its lowest site, or is the unique last ascending edge at a nonmaximum site. -/
theorem Complete.euler (g : Regular S h) (c : Complete ts) (hs : S.Nonempty) :
    ts.length + (rim S).length + 2 = 2*S.card := by
  obtain ⟨d,u⟩ := direction S
  obtain ⟨l,hl,nl,ml⟩ := c.rising g u hs
  have hn : (l ++ l.map Prod.swap).Nodup := by
    refine List.nodup_append.mpr ⟨hl,hl.map Prod.swap_injective,?_⟩
    rintro ⟨p,q⟩ he _ he' rfl
    exact ((ml _ _).mp he).2.not_ge ((ml _ _).mp ((mem_flip _).mp he')).2.le
  have perm : (pool ts).Perm (l ++ l.map Prod.swap) := by
    apply (List.perm_ext_iff_of_nodup (c.simple g) hn).mpr
    rintro ⟨p,q⟩
    rw [List.mem_append,mem_flip,ml,ml,c.pool_iff g]
    constructor
    · intro e
      rcases lt_or_gt_of_ne (u _ e.left _ e.right e.ne) with hh|hh
      · exact .inl ⟨e,hh⟩
      exact .inr ⟨e.symm,hh⟩
    rintro (⟨e,_⟩|⟨e,_⟩)
    · exact e
    exact e.symm
  have hc := perm.length_eq
  rw [pool_length,List.length_append,List.length_map] at hc
  omega

end GroemerDisks.Plane.Net
end

