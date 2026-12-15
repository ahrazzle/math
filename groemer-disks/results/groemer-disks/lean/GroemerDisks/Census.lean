module
public import GroemerDisks.Dual

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! Recover face and perimeter counts from a census of angle sectors.
A fan is a cyclic list of lifted headings. All that matters for summation
is that the last turn returns to the first heading plus a full turn. -/

structure Fan where
  start : ℝ
  rest : List ℝ

def Fan.sectors (a : Fan) := turnsFrom a.start (a.rest++[a.start+2*π])
def Fan.gaps (a : Fan) := a.sectors.map (fun x => π+x)

theorem telescopes (x y : ℝ) (l : List ℝ) :
    (turnsFrom x (l++[y])).sum=y-x := by
  induction l generalizing x with
  | nil => simp [turnsFrom]
  | cons a l ih =>
    rw [List.cons_append,turnsFrom,List.sum_cons,ih]
    ring

theorem Fan.total (a : Fan) : a.sectors.sum=2*π := by rw [sectors,telescopes]; ring

theorem Fan.gap_sum (a : Fan) : a.gaps.sum=(a.gaps.length+2:ℝ)*π := by
  have he (l : List ℝ) :
      (l.map (fun x => π+x)).sum=(l.length:ℝ)*π+l.sum := by
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,ih]
      ring
  rw [gaps,he,List.length_map,a.total]
  ring

def angles (f : Face) : List ℝ := [f.x,f.y,f.z]
def full (n : ℕ) (ss : List ℝ) : Prop := ∃ fans : List Fan, fans.length=n ∧
    ss.Perm (fans.flatMap Fan.sectors)

theorem full.total {n ss} (h : full n ss) : ss.sum=2*π*n := by
  obtain ⟨fs,rfl,hf⟩ := h
  rw [hf.sum_eq]
  clear hf
  induction fs with
  | nil => simp
  | cons a fs ih =>
    rw [List.flatMap_cons,List.sum_append,a.total,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem total_angles (fs : List Face) : (fs.flatMap angles).sum=fs.length*π := by
  induction fs with
  | nil => simp
  | cons a fs ih =>
    rw [List.flatMap_cons,List.sum_append,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    simp only [angles,List.sum_cons,List.sum_nil]
    linarith [a.sum]

/-- The b exterior gaps come from differences of successive lifted
headings plus π. For a repeated vertex include each separate gap in its fan.
An isolated vertex is accounted for separately. -/
structure Census (n b e : ℕ) (fs : List Face) : Prop where
  fans : ∃ a : Fan, a.gaps.length=b ∧ full n (fs.flatMap angles ++ a.gaps)
  sides : 3*fs.length+b=2*e

theorem Census.euler {n b e fs} (c : Census n b e fs) :
    fs.length+b+2=2*n ∧ e+b+3=3*n := by
  obtain ⟨a,hb,h⟩ := c.fans
  have hh := h.total
  rw [List.sum_append,total_angles,a.gap_sum,hb] at hh
  have he : (fs.length:ℝ)+b+2=2*n := by
    apply mul_right_cancel₀ pi_pos.ne'
    linarith
  have hz : fs.length+b+2=2*n := by exact_mod_cast he
  exact ⟨hz,by have := c.sides; omega⟩

def selected (a : Mark) : List ℝ :=
    (if a.p then [a.f.x] else []) ++
    (if a.q then [a.f.y] else []) ++
    (if a.r then [a.f.z] else [])

theorem selected_sum (a : Mark) : (selected a).sum=a.ang := by
  rcases a with ⟨f,p,q,r⟩
  cases p <;> cases q <;> cases r <;> simp [selected,Mark.ang,add_assoc]

theorem selected_count (a : Mark) : (selected a).length=a.count := by
  rcases a with ⟨f,p,q,r⟩
  cases p <;> cases q <;> cases r <;> simp [selected,Mark.count]

def inside (ms : List Mark) (fs : List Face) := ms.flatMap selected ++ fs.flatMap angles

theorem inside_count (ms : List Mark) (fs : List Face) :
    (inside ms fs).length=degree ms+3*fs.length := by
  have h1 : (ms.flatMap selected).length=degree ms := by
    induction ms with
    | nil => simp [degree]
    | cons a ms ih =>
      rw [List.flatMap_cons,List.length_append,selected_count,ih]
      simp [degree]
  have h2 : (fs.flatMap angles).length=3*fs.length := by
    induction fs with
    | nil => simp
    | cons a fs ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp [angles]; omega
  rw [inside,List.length_append,h1,h2]

theorem inside_turns {ms fs n} (h : full n (inside ms fs)) :
    turns ms+fs.length*π=2*π*n := by
  have ht : (ms.flatMap selected).sum=turns ms := by
    clear h
    induction ms with
    | nil => simp [turns]
    | cons a ms ih =>
      rw [List.flatMap_cons,List.sum_append,selected_sum,ih]
      simp [turns]
  rw [← h.total,inside,List.sum_append,total_angles,ht]

/-- Raw incidence of a boundary layer. There are s boundary vertices and
m others. Among E edges, e are internal, cross run between the two sets,
and rim join two boundary vertices, including chords. -/
structure Split (s m b E e : ℕ) (ms : List Mark) (fs : List Face) : Prop where
  outer : s ≤ b
  fans : full m (inside ms fs)
  edges : ∃ cross rim : ℕ, E=e+cross+rim ∧ (inside ms fs).length=2*e+cross ∧
    s ≤ rim+1 ∧ (s=b → b ≤ rim)

theorem Split.peel_cost {s m b E e c ms fs}
    (h : Split s m b E e ms fs) (ho : E+b+3=3*(s+m)) (hi : e+c+3=3*m) :
    c+6 ≤ b+posCurv m fs.length ms := by
  obtain ⟨x,y,h1,h2,h3,h4⟩ := h.edges
  rw [inside_count] at h2
  have hs := h.outer
  unfold posCurv
  by_cases he : s=b
  · specialize h4 he
    omega
  omega

/-- The final Boolean marks a connected node. Siblings use three
virtual exterior edges per join, preserving the edge identity. -/
inductive Rings : ℕ → ℕ → ℕ → List Face → Bool → Prop
  | point : Rings 1 0 0 [] true
  | outer {s b E fs} : s ≤ b → Census s b E fs → Rings s b E fs true
  | join {m n b c E e fs gs u v} : Rings n b E fs u → Rings m c e gs v →
      Rings (n+m) (b+c+3) (E+e) (fs++gs) false
  | peel {s m b E e c ms fs u} : Rings m c e fs u → Split s m b E e ms fs →
      Census (s+m) b E (ms.map Mark.f++fs) → Rings (s+m) b E (ms.map Mark.f++fs) true

theorem Rings.data {n b E fs u} (h : Rings n b E fs u) :
    E+b+3=3*n ∧ (u=true → fs.length+b+2=2*n) ∧ ∃ r, Peels n b r fs := by
  induction h with
  | point => exact ⟨by decide,by simp,0,.point⟩
  | outer hs hc => exact ⟨hc.euler.2,fun _ => hc.euler.1,0,.outside hs⟩
  | join _ _ ih jh =>
    obtain ⟨he,_,r,hr⟩ := ih
    obtain ⟨hf,_,t,ht⟩ := jh
    exact ⟨by omega,by simp,r+t,.join hr ht⟩
  | @peel s m b E e c ms fs u _ hd hc ih =>
    obtain ⟨he,_,r,hr⟩ := ih
    exact ⟨hc.euler.2,fun _ => hc.euler.1,_,.peel ms hr hd.outer
      (inside_turns hd.fans) (hd.peel_cost hc.euler.2 he)⟩

end GroemerDisks.Plane
end

