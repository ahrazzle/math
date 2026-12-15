module
public import GroemerDisks.Remaining
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

variable {S : Finset ℂ} {h : Height} {p q r : ℂ}
open scoped Classical
variable {U I : Finset ℂ} {ts us : List (Panel S h)} {w v : List Arc}

def Mono (d : List Arc) (f : ℂ → ℂ) := ∀ e ∈ d, f e.1 = f e.2

/-- The last field counts components by allowing any coloring constant
on edges. Isolated vertices get a vote too. -/
structure Patch (U : Finset ℂ) (ts : List (Panel S h)) (w : List Arc) : Prop where
  bal : Balanced ts w
  sub : U ⊆ S
  sites : ∀ e ∈ graph ts w, e.1 ∈ U
  chi : ∀ f, Mono (graph ts w) f →
    2*(U.image f).card + ts.length + w.length ≤ 2*U.card

theorem Patch.both (a : Patch U ts w) (e : Arc) (he : e ∈ graph ts w) :
    e.1 ∈ U ∧ e.2 ∈ U := ⟨a.sites e he,a.sites e.swap (a.bal.flip _ he)⟩

theorem complete_mono (g : Regular S h) (c : Complete ts)
    (f : ℂ → ℂ) (hf : Mono (pool ts) f) (hn : S.Nonempty) :
    (S.image f).card ≤ 1 := by
  obtain ⟨d,hd⟩ := direction S
  obtain ⟨m,hm,hmax⟩ := S.exists_max_image (dot d) hn
  have aux : ∀ x ∈ S, f x=f m := by
    by_contra! bad
    obtain ⟨x,hx,he⟩ := bad
    obtain ⟨p,hp,top⟩ := (S.filter fun y => f y ≠ f m).exists_max_image
      (dot d) ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    obtain ⟨hp,hne⟩ := mem_filter.mp hp
    have lt := lt_of_le_of_ne (hmax p hp) (hd _ hp _ hm (fun h => hne (congrArg f h)))
    obtain ⟨q,e,hq⟩ := g.ascend hp d ⟨m,hm,by rw [diff_dot]; exact sub_pos.mpr lt⟩
    have eq : f p=f q := hf _ ((c.pool_iff g).mpr e)
    rw [diff_dot] at hq
    exact (sub_pos.mp hq).not_ge (top q (mem_filter.mpr ⟨e.right,eq ▸ hne⟩))
  exact card_le_one.mpr (by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (aux x hx).trans (aux y hy).symm)

theorem Complete.patch (g : Regular S h) (c : Complete ts) (hn : S.Nonempty) :
    Patch S ts (rim S) := by
  refine ⟨c.balanced g,Subset.rfl,fun e he => ((c.balanced g).real _ he).left,?_⟩
  intro f hf
  have := complete_mono g c f hf hn
  have := c.euler g hn
  omega

theorem Patch.move (a : Patch U ts w) (pt : ts.Perm us) (pw : w.Perm v) :
    Patch U us v := by
  have hp : (graph ts w).Perm (graph us v) :=
    (pt.flatMap_right Panel.arcs).append (pw.map Prod.swap)
  refine ⟨a.bal.move pt pw,a.sub,fun e he => a.sites _ (hp.mem_iff.mpr he),?_⟩
  intro f hf
  rw [← pt.length_eq,← pw.length_eq]
  exact a.chi _ (fun e he => hf _ (hp.mem_iff.mp he))

theorem Patch.drop (a : Panel S h) (b : Patch U (a::ts) ((a.p,a.q)::w)) :
    Patch U ts (splitAt a w) := by
  have hp := remove_perm a ts w
  refine ⟨b.bal.drop a,b.sub,fun e he => b.sites _ (hp.mem_iff.mpr (by simp [he])),?_⟩
  intro f hf
  have hx : f a.r=f a.p := hf (a.r,a.p) (List.mem_append_right _ (by simp [splitAt]))
  have hy : f a.q=f a.r := hf (a.q,a.r) (List.mem_append_right _ (by simp [splitAt]))
  have hc := b.chi f (by
    intro e he
    have hh := hp.mem_iff.mp he
    simp only [List.mem_cons] at hh
    rcases hh with rfl|rfl|hh
    · exact (hy.trans hx).symm
    · exact hy.trans hx
    exact hf _ hh)
  simp only [splitAt,List.length_cons] at hc ⊢
  omega

theorem Patch.budget (b : Patch U ts w) (hn : U.Nonempty) :
    ∃ k, 2*k+2+ts.length+w.length ≤ 2*U.card ∧
    ∀ f, Mono (graph ts w) f → (U.image f).card ≤ k+1 := by
  let k := (2*U.card-ts.length-w.length-2)/2
  have h0 := b.chi (fun _ => 0) (fun _ _ => rfl)
  have hp := card_pos.mpr (hn.image (fun _ => (0:ℂ)))
  refine ⟨k,?_,?_⟩
  · unfold k; omega
  intro f hf
  have := b.chi f hf
  unfold k
  omega

end GroemerDisks.Plane.Net
end

