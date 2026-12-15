module
public import GroemerDisks.Lattice
@[expose] public section
noncomputable section
namespace GroemerDisks.Plane.Net
open Real Finset
set_option maxHeartbeats 2500000

open Filter Topology
/-! Choose a generic height on a finite point set. We perturb only the
auxiliary heights. In the original plane, all points keep their positions.
A nonzero in-circle sign stays unchanged in the direction needed below. -/

def orient (p q r : ℂ) := det (q-p) (r-p)
def parab (p : ℂ) := dot p p
abbrev Height := ℂ → ℝ

/-- Signed lifting determinant with point s tested against the plane pqr. -/
def gap (h : Height) (p q r s : ℂ) :=
  orient p q r * (h s - h p) - orient p s r * (h q - h p) -
    orient p q s * (h r - h p)

def slack (h : Height) (p c x : ℂ) := h x - h p - 2*dot c (x-p)

theorem slack_sq (p c x : ℂ) :
    slack parab p c x = dist c x ^ 2 - dist c p ^ 2 := by
  rw [dist_eq_norm,dist_eq_norm,← dot_norm,← dot_norm]
  simp only [parab, slack, dot, Complex.sub_re, Complex.sub_im]
  ring

theorem rotate (p q r : ℂ) : orient q r p = orient p q r := by
  simp only [orient,det,Complex.sub_re,Complex.sub_im]
  ring

theorem reverse (p q r : ℂ) : orient q p r = -orient p q r := by
  simp only [orient,det,Complex.sub_re,Complex.sub_im]
  ring

theorem gap_slack (h : Height) (p q r s c : ℂ) :
    gap h p q r s = orient p q r * slack h p c s -
      orient p s r * slack h p c q - orient p q s * slack h p c r := by
  simp only [gap,slack,orient,det,dot,Complex.sub_re,Complex.sub_im]
  ring

theorem slack_move (h : Height) (p q c x : ℂ) :
    slack h q c x = slack h p c x - slack h p c q := by
  simp only [slack,dot,Complex.sub_re,Complex.sub_im]
  ring

@[simp] theorem slack_self (h : Height) (p c : ℂ) : slack h p c p = 0 := by
  simp [slack,dot]

structure Regular (S : Finset ℂ) (h : Height) : Prop where
  strict : ∀ p ∈ S, ∀ x ∈ S, x ≠ p → 0 < slack h p p x
  generic : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ x ∈ S,
    0 < orient p q r → x ≠ p → x ≠ q → x ≠ r → gap h p q r x ≠ 0
  preserve : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ x ∈ S,
    0 ≤ gap h p q r x → 0 ≤ gap parab p q r x

private def Good (S : Finset ℂ) (h : Height) : Prop :=
  (∀ p ∈ S, ∀ x ∈ S, x ≠ p → 0 < slack h p p x) ∧
  (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, ∀ x ∈ S,
      gap parab p q r x < 0 → gap h p q r x < 0)

private def change (h : Height) (s : ℂ) (t : ℝ) : Height :=
  fun x => h x + t * (if x = s then 1 else 0)

private theorem cont (h : Height) (s x : ℂ) :
    ContinuousAt (fun t => change h s t x) 0 :=
  continuousAt_const.add (continuousAt_id.mul continuousAt_const)

private theorem contGap (h : Height) (s p q r x : ℂ) :
    ContinuousAt (fun t => gap (change h s t) p q r x) 0 :=
  ((continuousAt_const.mul ((cont h s x).sub (cont h s p))).sub
    (continuousAt_const.mul ((cont h s q).sub (cont h s p)))).sub
      (continuousAt_const.mul ((cont h s r).sub (cont h s p)))

@[simp] private theorem change_zero (h : Height) (s : ℂ) : change h s 0=h := by
  funext x; simp [change]

private theorem openGood {S : Finset ℂ} {h : Height} (hh : Good S h) (s : ℂ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Good S (change h s t) := by
  unfold Good
  apply Filter.Eventually.and
  · apply S.eventually_all.mpr
    intro p hp
    apply S.eventually_all.mpr
    intro x hx
    by_cases e : x = p
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    have hc : ContinuousAt (fun t => slack (change h s t) p p x) 0 :=
      ((cont h s x).sub (cont h s p)).sub continuousAt_const
    exact (continuousAt_const.eventually_lt hc (show (0:ℝ) < slack (change h s 0) p p x
      by rw [change_zero];exact hh.1 p hp x hx e)).mono fun _ ht _ => ht
  apply S.eventually_all.mpr
  intro p hp
  apply S.eventually_all.mpr
  intro q hq
  apply S.eventually_all.mpr
  intro r hr
  apply S.eventually_all.mpr
  intro x hx
  by_cases e : gap parab p q r x < 0
  · exact ((contGap h s p q r x).eventually_lt continuousAt_const
      (show gap (change h s 0) p q r x < (0:ℝ)
        by rw [change_zero];exact hh.2 p hp q hq r hr x hx e)).mono fun _ ht _ => ht
  exact Eventually.of_forall fun _ hn => (e hn).elim

abbrev Quad := ℂ × ℂ × ℂ × ℂ
private def valid (a : Quad) :=
  0 < orient a.1 a.2.1 a.2.2.1 ∧ a.2.2.2 ≠ a.1 ∧ a.2.2.2 ≠ a.2.1 ∧ a.2.2.2 ≠ a.2.2.1
private def evalGap (h : Height) (a : Quad) := gap h a.1 a.2.1 a.2.2.1 a.2.2.2

private theorem avoid (S : Finset ℂ) (A : Finset Quad) :
    ∃ h, Good S h ∧ ∀ a ∈ A, valid a → evalGap h a ≠ 0 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨parab,⟨?_,fun _ _ _ _ _ _ _ _ e => e⟩,by simp⟩
    intro p _ x _ h
    rw [slack_sq,dist_self,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact pow_pos (dist_pos.mpr (Ne.symm h)) _
  | @insert a A _ ih =>
    obtain ⟨h,hg,ha⟩ := ih
    by_cases hv : valid a ∧ evalGap h a = 0
    · rcases a with ⟨p,q,r,s⟩
      have ho : ∀ᶠ t in 𝓝 (0:ℝ), ∀ b ∈ A, valid b → evalGap (change h s t) b ≠ 0 := by
        apply A.eventually_all.mpr
        intro b hb
        by_cases he : valid b
        · have hh : ContinuousAt (fun t => evalGap (change h s t) b) 0 := contGap _ _ _ _ _ _
          have hn : evalGap (change h s 0) b ≠ 0 := by rw [change_zero];exact ha b hb he
          exact (hh.eventually_ne hn).mono fun _ ht _ => ht
        exact Eventually.of_forall fun _ hn => (he hn).elim
      obtain ⟨t,⟨ht,hu⟩,hp⟩ := (((openGood hg s).and ho).filter_mono
        (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and self_mem_nhdsWithin |>.exists
      refine ⟨_,ht,?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · intro hval
        obtain ⟨hd,e1,e2,e3⟩ := hval
        have hid : gap (change h s t) p q r s = gap h p q r s + t*orient p q r := by
          simp only [gap,change,ite_true,ite_eq_right (Ne.symm e1),ite_eq_right (Ne.symm e2),
            ite_eq_right (Ne.symm e3)]
          ring
        change gap (change h s t) p q r s ≠ 0
        rw [hid,show gap h p q r s=0 from hv.2,zero_add]
        exact (mul_pos (show 0 < t from hp) hd).ne'
      exact hu b hb
    exact ⟨h,hg,fun b hb he => (mem_insert.mp hb).elim
      (fun hba => by subst b;exact fun h0 => hv ⟨he,h0⟩) (fun hb' => ha b hb' he)⟩

theorem regular_exists (S : Finset ℂ) : ∃ h, Regular S h := by
  obtain ⟨h,hg,ha⟩ := avoid S (S ×ˢ S ×ˢ S ×ˢ S)
  refine ⟨h,hg.1,?_,?_⟩
  · intro p hp q hq r hr x hx e a b c
    exact ha (p,q,r,x) (by simp [hp,hq,hr,hx]) ⟨e,a,b,c⟩
  intro p hp q hq r hr x hx h0
  exact le_of_not_gt fun h1 => (hg.2 p hp q hq r hr x hx h1).not_ge h0

end GroemerDisks.Plane.Net
end

