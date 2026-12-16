module

/-!
# A kernel-checked cover of the upper spectrum

This file depends only on `Init`. It restates `Gap`, `HasParameters` and the band
lemma of `UpperSpectrum` over natural numbers. Additive complements replace
subtraction. For every n ≥ 143 it shows that each shifted target T between
U(n) + 9(n+2) and the balanced product has integer parameters.

Two arithmetic facts drive the proof. A band of modulus B misses only targets with
B dividing T+1 or T+2. If four consecutive even moduli all miss T, they divide the
same even neighbour of T, so the product of the four moduli is at most 48(T+2).
The top blocks of a single band are then filled individually. Each residue class
n = r + 24t with 143 ≤ r ≤ 166 has one certificate whose entries are polynomials
in t. The kernel checks every identity and coefficientwise inequality, so one
certificate covers the class for all t. This replaces both the finite calculation
for n ≤ 511 and the estimates for n ≥ 512. `UpperSpectrum.lean` transfers the
result to the integer definitions.
-/

@[expose] public section
namespace UpperSpectrum.FiniteCover

theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_add]

theorem swap (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a b, assoc]

def Same (a b : Nat) := a = b
scoped macro "poly" : tactic => `(tactic| (
  change Same _ _
  simp only [dist, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.mul_zero,
    Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    assoc, Nat.mul_comm, swap] <;> rfl))

theorem cancel {a b c : Nat} (h : a+b ≤ a+c) : b ≤ c :=
  Nat.le_of_not_lt fun e => Nat.not_lt_of_ge h (Nat.add_lt_add_left e a)

theorem equal {a b c : Nat} (h : a+b = a+c) : b = c :=
  Nat.le_antisymm (cancel (Nat.le_of_eq h)) (cancel (Nat.le_of_eq h.symm))

theorem mc {a b c : Nat} (p : 0 < a) (h : a*b = a*c) : b = c :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) p)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) p)

theorem divide (n b : Nat) (p : 0 < b) : ∃ q r, n = b*q+r ∧ r < b := by
  induction n with
  | zero => exact ⟨0,0,rfl,p⟩
  | succ n ih =>
    obtain ⟨q,r,e,h⟩ := ih
    cases Nat.eq_or_lt_of_le h with
    | inl t => exact ⟨q+1,0, by rw [e, Nat.mul_succ, ← t, Nat.add_zero]; rfl, p⟩
    | inr t => exact ⟨q,r+1, by rw [e]; rfl,t⟩

def Multiple (b n : Nat) := ∃ q, n = b*q

theorem between {b n q : Nat} (l : b*q < n) (u : n < b*(q+1)) : ¬ Multiple b n := by
  rintro ⟨k,rfl⟩
  cases Nat.lt_or_ge q k with
  | inl h => exact Nat.not_lt_of_ge (Nat.mul_le_mul_left b h) u
  | inr h => exact Nat.not_lt_of_ge (Nat.mul_le_mul_left b h) l

theorem diff {b x y z : Nat} (p : 0 < b) (e : x+z = y)
    (h : Multiple b x) (g : Multiple b y) : Multiple b z := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  obtain ⟨d,rfl⟩ := Nat.le.dest (Nat.le_of_mul_le_mul_left (Nat.le.intro e) p)
  rw [Nat.mul_add] at e
  exact ⟨d,equal e⟩

-- Eliminate a pair of outer factors while retaining the common middle.
theorem join {a d m x : Nat} (p : 0 < a) (pm : 0 < m)
    (l : Multiple (m*a) x) (r : Multiple (m*(a+d)) x) :
    Multiple (m*a*(a+d)) (d*x) := by
  obtain ⟨i,ei⟩ := l
  obtain ⟨j,ej⟩ := r
  have e := ei.symm.trans ej
  rw [assoc, assoc] at e
  have f := mc pm e
  rw [dist] at f
  obtain ⟨k,ek⟩ := diff p f.symm ⟨j,rfl⟩ ⟨i,rfl⟩
  exact ⟨k,by rw [ej]; calc
    _ = m*(a+d)*(d*j) := by poly
    _ = _ := by rw [ek]; poly⟩

theorem pair {a x : Nat} (p : 0 < a) (l : Multiple a x) (r : Multiple (a+2) x) :
    Multiple (a*(a+2)) (2*x) := by
  have e := join (m:=1) (d:=2) p (Nat.lt_succ_self 0)
    (by rw [Nat.one_mul]; exact l) (by rw [Nat.one_mul]; exact r)
  rw [Nat.one_mul] at e
  exact e

theorem triple {a x : Nat} (p : 0 < a) (l : Multiple a x)
    (r : Multiple (a+2) x) (s : Multiple (a+4) x) :
    Multiple ((a+2)*a*(a+4)) (4*(2*x)) := by
  have q := Nat.lt_trans p (Nat.lt_succ_self a)
  have u := Nat.lt_trans q (Nat.lt_succ_self _)
  apply join (d:=4) p u
  · rw [Nat.mul_comm]; exact pair p l r
  · exact pair u r s

theorem four_bound {a x : Nat} (p : 0 < a) (px : 0 < x)
    (l : Multiple a x) (r : Multiple (a+2) x) (s : Multiple (a+4) x)
    (t : Multiple (a+6) x) : (a+2)*(a+4)*a*(a+6) ≤ 48*x := by
  have u := Nat.lt_trans p (Nat.lt_succ_self _)
  have v := Nat.lt_trans u (Nat.lt_succ_self _)
  have w := Nat.lt_trans (Nat.lt_trans v (Nat.lt_succ_self _)) (Nat.lt_succ_self _)
  have h := join (m:=(a+2)*(a+4)) (d:=6) p (Nat.mul_pos v w) (x:=4*(2*x))
    (by rw [assoc, Nat.mul_comm (a+4) a, ← assoc]; exact triple p l r s)
    (by rw [Nat.mul_comm (a+2)]; exact triple v r s t)
  rw [← assoc, ← assoc] at h
  obtain ⟨k,e⟩ := h
  change 48*x = _ at e
  cases k with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq e) (Nat.mul_pos (by decide) px))
  | succ k =>
    rw [e, Nat.mul_succ]
    exact Nat.le_add_left _ _

def Good (b t : Nat) := ¬ Multiple b (t+1) ∧ ¬ Multiple b (t+2)

theorem evenMiss {a t : Nat} (e : Multiple 2 a) (h : ¬ Good a t) :
    (Multiple 2 (t+1) → Multiple a (t+1)) ∧ (¬ Multiple 2 (t+1) → Multiple a (t+2)) := by
  obtain ⟨k,rfl⟩ := e
  have lift : ∀ {x}, Multiple (2*k) x → Multiple 2 x := by
    rintro x ⟨j,rfl⟩
    exact ⟨k*j,assoc _ _ _⟩
  have alt (x : Nat) : Multiple (2*k) x ∨ ¬ Multiple (2*k) x := by
    cases k with
    | zero =>
      cases x with
      | zero => exact .inl ⟨0,rfl⟩
      | succ x =>
        right
        rintro ⟨i,hi⟩
        rw [Nat.mul_zero,Nat.zero_mul] at hi
        exact Nat.noConfusion hi
    | succ k =>
      obtain ⟨q,r,f,g⟩ := divide x (2*(k+1)) (Nat.mul_pos (by decide) (Nat.succ_pos _))
      cases r with
      | zero => exact .inl ⟨q,f⟩
      | succ r =>
        right
        rw [f]
        exact between (Nat.add_lt_add_left (Nat.succ_pos r) _) (by
          rw [Nat.mul_succ]; exact Nat.add_lt_add_left g _)
  cases alt (t+1) with
  | inl f => exact ⟨fun _ => f, fun g => False.elim (g (lift f))⟩
  | inr f =>
    cases alt (t+2) with
    | inr g => exact False.elim (h ⟨f,g⟩)
    | inl g => exact ⟨fun u => False.elim (between (b:=2) (q:=0) (n:=1)
        (by decide) (by decide) (diff (by decide) rfl u (lift g))),fun _ => g⟩

-- Additive complements avoid truncated subtraction throughout.
def Gap (a b c d : Nat) : Prop :=
  d = 0 ∨
  (∃ x y z u v w : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧
    a = x+u ∧ b = y+v ∧ c = z+w ∧ d = x*y*z ∧ d ≤ u*v*w) ∨
  (∃ k t u w : Nat, a = u+1 ∧ c = w+1 ∧ a*k ≤ u*w ∧ t ≤ b ∧ d = (b+3)*k+(t+3))

def HasParameters (n T : Nat) :=
  ∃ a b c d : Nat, 2 ≤ a ∧ 1 ≤ b ∧ 2 ≤ c ∧ a+b+c+1 = n ∧
    T+d = (b+3)*((a+3)*(c+3)) ∧ Gap a b c d

theorem first_gaps {a b c d : Nat} (ha : 2 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (h : d ≤ b+3) : Gap a b c d := by
  obtain ⟨u,rfl⟩ := Nat.le.dest ha
  obtain ⟨v,rfl⟩ := Nat.le.dest hb
  obtain ⟨w,rfl⟩ := Nat.le.dest hc
  match d with
  | 0 => exact .inl rfl
  | 1 => exact .inr (.inl ⟨1,1,1,1+u,2+v,2+w,by decide,by decide,by decide,
      Nat.le_add_right 1 _,Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right _ _),
      Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right _ _),Nat.add_assoc 1 1 u,
      Nat.add_assoc 1 2 v,Nat.add_assoc 1 2 w,rfl,
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right 1 u) (Nat.le_trans
        (by decide : 1 ≤ 2) (Nat.le_add_right 2 v))) (Nat.le_trans
        (by decide : 1 ≤ 2) (Nat.le_add_right 2 w))⟩)
  | 2 => exact .inr (.inl ⟨1,1,2,1+u,2+v,1+w,by decide,by decide,by decide,
      Nat.le_add_right 1 _,Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right _ _),
      Nat.le_add_right 1 _,Nat.add_assoc 1 1 u,Nat.add_assoc 1 2 v,Nat.add_assoc 2 1 w,rfl,
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right 1 u) (Nat.le_add_right 2 v))
        (Nat.le_add_right 1 w)⟩)
  | t+3 =>
    exact .inr (.inr ⟨0,t,1+u,2+w,by rw [Nat.add_right_comm 1 u 1],
      by rw [Nat.add_right_comm 2 w 1],Nat.zero_le _,by
        rw [Nat.add_comm t, Nat.add_comm (3+v)] at h
        exact cancel h, (Nat.zero_add _).symm⟩)

theorem top_interval {a b c d : Nat} (ha : 2 ≤ a) (ac : a ≤ c) (cb : c ≤ b)
    (bal : b ≤ a+1) (size : 8 ≤ a+b+c) (h : d ≤ b+3) : Gap a b c d := by
  have hc : 3 ≤ c := Nat.le_of_not_lt fun bad =>
    Nat.not_lt_of_ge size (Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add (Nat.le_trans ac (Nat.le_of_lt_succ bad))
        (Nat.le_trans bal (Nat.succ_le_succ (Nat.le_trans ac (Nat.le_of_lt_succ bad)))))
        (Nat.le_of_lt_succ bad)) (by decide))
  exact first_gaps ha (Nat.le_trans hc cb) hc h

theorem step_height (a j : Nat) :
    (a+2)*(a+j+4)+(j+1) = (a+3)*(a+j+3) := by
  change (a+2)*(a+j+3+1)+(j+1) = (a+2+1)*(a+j+3)
  rw [Nat.mul_succ,Nat.succ_mul (a+2),Nat.add_assoc]
  exact congrArg _ (by change a+2+(j+1) = a+j+2+1; poly)

theorem stair_block {u j b T : Nat} (sq : u+1+(u+1+j) ≤ (u+1)*(u+1)+1)
    (lo : (b+3)*((u+1+2)*(u+1+j+4)) ≤ T)
    (hi : T ≤ (b+3)*((u+1+3)*(u+1+j+3))) (g : Good (b+3) T) :
    ∃ d, T+d = (b+3)*((u+1+3)*(u+1+j+3)) ∧ Gap (u+1) b (u+1+j) d := by
  obtain ⟨d,e⟩ := Nat.le.dest hi
  refine ⟨d,e,?_⟩
  have bd : d ≤ (b+3)*(j+1) := by
    rw [← step_height, Nat.mul_add] at e
    exact cancel (Nat.le_trans (Nat.add_le_add_right lo d) (Nat.le_of_eq e))
  have cap : (u+1)*j ≤ u*(u+j) := by
    apply cancel (a:=u+1+u+1)
    calc
      _ = (u+1+(u+1+j))+u*j := by poly
      _ ≤ _ := Nat.add_le_add_right sq (u*j)
      _ = _ := by poly
  have make (k t : Nat) (hk : k ≤ j) (ht : t ≤ b) (f : d = (b+3)*k+(t+3)) :
      Gap (u+1) b (u+1+j) d :=
    .inr (.inr ⟨k,t,u,u+j,rfl,Nat.add_right_comm _ _ _,
      Nat.le_trans (Nat.mul_le_mul_left _ hk) cap,ht,f⟩)
  obtain ⟨q,r,f,h⟩ := divide d (b+3) (Nat.succ_pos _)
  have bad (i : Nat) (z : r = i) : Multiple (b+3) (T+i) := by
    rw [z] at f
    apply diff (Nat.succ_pos _) (x:=(b+3)*q) (y:=T+d) _ ⟨q,rfl⟩ ⟨_,e⟩
    rw [f,Nat.add_left_comm]
  rw [f] at bd
  match r with
  | 0 =>
    cases q with
    | zero => exact .inl f
    | succ q =>
      exact make q b (Nat.le_of_lt_succ (Nat.le_of_mul_le_mul_left bd (Nat.succ_pos _)))
        (Nat.le_refl _) (by rw [f,Nat.mul_succ,Nat.add_zero])
  | 1 => exact False.elim (g.1 (bad 1 rfl))
  | 2 => exact False.elim (g.2 (bad 2 rfl))
  | t+3 =>
    have lt := Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.succ_pos (t+2)) _) bd
    have le : q ≤ j := Nat.le_of_not_lt fun hj =>
      Nat.not_lt_of_ge (Nat.mul_le_mul_left _ hj) lt
    exact make q t le (by have m := Nat.le_of_lt h; rw [Nat.add_comm t, Nat.add_comm b] at m; exact cancel m) f

def Band (n L H B : Nat) :=
  ∀ T, L ≤ T → T ≤ H → (Good B T ∨ H ≤ T+2) → HasParameters n T

theorem fixed_interval {K a b c w : Nat}
    (hb : 3 ≤ b) (hk : 3 ≤ K) (fit : K ≤ a) (ac : a ≤ c)
    (sum : K+w = a+c) (sq : a+c ≤ K*K+1) :
    Band (a+b+c+1) ((b+3)*((K+2)*(w+4))) ((b+3)*((a+3)*(c+3))) (b+3) := by
  intro T lo hi ok
  have ha := Nat.le_trans hk fit
  have two : 2 ≤ a := Nat.le_trans (by decide : 2 ≤ 3) ha
  have one : 1 ≤ b := Nat.le_trans (by decide : 1 ≤ 3) hb
  cases ok with
  | inr h =>
    obtain ⟨d,e⟩ := Nat.le.dest hi
    exact ⟨a,b,c,d,two,one,Nat.le_trans two ac,rfl,e,first_gaps two hb (Nat.le_trans ha ac)
      (Nat.le_trans (cancel (Nat.le_trans (Nat.le_of_eq e) h))
        (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_left _ _)))⟩
  | inl g =>
    clear ha two
    induction a generalizing c with
    | zero => exact False.elim (Nat.not_lt_of_ge fit (Nat.le_trans (by decide : 1 ≤ 3) hk))
    | succ u ih =>
      have ha := Nat.le_trans hk fit
      have two : 2 ≤ u+1 := Nat.le_trans (by decide : 2 ≤ 3) ha
      cases Nat.lt_or_ge T ((b+3)*((u+1+2)*(c+4))) with
      | inl low =>
        have lt : K < u+1 := by
          cases Nat.eq_or_lt_of_le fit with
          | inr t => exact t
          | inl t =>
            rw [t] at sum lo
            rw [equal sum] at lo
            exact False.elim (Nat.not_lt_of_ge lo low)
        have e : u+1+c = u+(c+1) := Nat.succ_add _ _
        rw [e] at sum sq
        have h := ih (Nat.le_of_lt_succ lt) (Nat.le_trans (Nat.le_succ _)
          (Nat.le_trans ac (Nat.le_succ _))) sum sq (Nat.le_of_lt low)
        rw [show u+1+b+c+1 = u+b+(c+1)+1 by poly]
        exact h
      | inr lower =>
        obtain ⟨j,rfl⟩ := Nat.le.dest ac
        obtain ⟨d,e,f⟩ := stair_block (Nat.le_trans sq
          (Nat.succ_le_succ (Nat.mul_le_mul fit fit))) lower hi g
        exact ⟨_,_,_,d,two,one,Nat.le_trans two (Nat.le_add_right _ _),rfl,e,f⟩

def Covers (n l h : Nat) := ∀ T, l ≤ T → T ≤ h → HasParameters n T

def Fits (n l h b : Nat) := ∀ t, l ≤ t → t ≤ h → Good b t → HasParameters n t

theorem evenCover {n l h a : Nat} (p : 0 < a) (even : Multiple 2 a)
    (bound : 48*(h+2) < (a+2)*(a+4)*a*(a+6))
    (f : Fits n l h a) (g : Fits n l h (a+2))
    (i : Fits n l h (a+4)) (j : Fits n l h (a+6)) : Covers n l h := by
  intro T lo hi
  have next {b} (e : Multiple 2 b) : Multiple 2 (b+2) := by
    obtain ⟨q,rfl⟩ := e
    exact ⟨q+1,(Nat.mul_succ _ _).symm⟩
  have go (x : Nat) (px : 0 < x) (ux : x ≤ h+2)
      (hx : (x = T+1 ∧ Multiple 2 (T+1)) ∨ (x = T+2 ∧ ¬ Multiple 2 (T+1))) :
      HasParameters n T := by
    have test {b : Nat} (pb : 0 < b) (e : Multiple 2 b) (k : Fits n l h b) :
        HasParameters n T ∨ Multiple b x := by
      obtain ⟨q,r,eq,rlt⟩ := divide x b pb
      cases r with
      | zero => exact .inr ⟨q,eq⟩
      | succ r =>
        have nm : ¬ Multiple b x := by
          rw [eq]
          exact between (Nat.add_lt_add_left (Nat.succ_pos r) _)
            (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left rlt _)
        have dec (y : Nat) : Multiple b y ∨ ¬ Multiple b y := by
          obtain ⟨v,s,ee,ss⟩ := divide y b pb
          cases s with
          | zero => exact .inl ⟨v,ee⟩
          | succ s =>
            rw [ee]
            exact .inr (between (Nat.add_lt_add_left (Nat.succ_pos s) _)
              (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left ss _))
        left
        apply k T lo hi
        have force (m : ¬ Good b T) : False := by
          have u := evenMiss e m
          rcases hx with ⟨rfl,v⟩ | ⟨rfl,v⟩
          · exact nm (u.1 v)
          · exact nm (u.2 v)
        rcases dec (T+1) with v|v
        · exact False.elim (force fun z => z.1 v)
        rcases dec (T+2) with w|w
        · exact False.elim (force fun z => z.2 w)
        exact ⟨v,w⟩
    rcases test p even f with v|v
    · exact v
    rcases test (Nat.lt_of_lt_of_le p (Nat.le_add_right _ _)) (next even) g with w|w
    · exact w
    rcases test (Nat.lt_of_lt_of_le p (Nat.le_add_right a 4)) (next (next even)) i with y|y
    · exact y
    rcases test (Nat.lt_of_lt_of_le p (Nat.le_add_right a 6)) (next (next (next even))) j with z|z
    · exact z
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans (four_bound p px v w y z)
      (Nat.mul_le_mul_left _ ux)) bound)
  obtain ⟨q,r,e,s⟩ := divide (T+1) 2 (by decide)
  cases r with
  | zero => exact go _ (Nat.succ_pos T) (Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_succ _)) (.inl ⟨rfl,q,e⟩)
  | succ r =>
    have m : ¬ Multiple 2 (T+1) := by
      rw [e]
      exact between (Nat.add_lt_add_left (Nat.succ_pos r) _)
        (by rw [Nat.mul_succ]; exact Nat.add_lt_add_left s _)
    exact go _ (Nat.succ_pos (T+1)) (Nat.succ_le_succ (Nat.succ_le_succ hi)) (.inr ⟨rfl,m⟩)

-- The only possible misses in one period are the last two predecessors.
theorem period {n l h b q u v : Nat} (pb : 3 ≤ b) (f : Fits n l h b)
    (low : b*q ≤ l) (high : h = b*(q+1)) (eu : u+1 = h) (ev : v+2 = h)
    (hu : HasParameters n u) (hv : HasParameters n v) : Covers n l h := by
  intro t a c
  cases Nat.eq_or_lt_of_le c with
  | inl e =>
    subst t
    apply f _ a c
    rw [high]
    exact ⟨between (Nat.lt_succ_self _) (by rw [Nat.mul_succ b (q+1)]; exact Nat.add_lt_add_left (Nat.le_trans (by decide : 2 ≤ 3) pb) _),
      between (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) (by rw [Nat.mul_succ b (q+1)]; exact Nat.add_lt_add_left pb _)⟩
  | inr e =>
    cases Nat.eq_or_lt_of_le e with
    | inl x => exact (Nat.succ.inj (eu.trans x.symm)) ▸ hu
    | inr x =>
      cases Nat.eq_or_lt_of_le x with
      | inl y => exact (Nat.succ.inj (Nat.succ.inj (ev.trans y.symm))) ▸ hv
      | inr y =>
        rw [high] at x y
        exact f t a c ⟨between (Nat.succ_le_succ (Nat.le_trans low a)) x,
          between (Nat.lt_trans (Nat.succ_le_succ (Nat.le_trans low a)) (Nat.lt_succ_self _)) y⟩

-- Polynomials in a nonnegative integer, constant coefficient first.
abbrev P := List Nat
def val (t : Nat) : P → Nat
  | [] => 0
  | a::p => a + t*val t p

def plus : P → P → P
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::plus p q

def scale (a : Nat) : P → P
  | [] => []
  | b::p => (a*b)::scale a p

def times : P → P → P
  | [], _ => []
  | a::p,q => plus (scale a q) (0::times p q)

def below : P → P → Bool
  | [], _ => true
  | a::p, [] => a == 0 && below p []
  | a::p, b::q => decide (a ≤ b) && below p q

scoped infixl:65 " +: " => plus
scoped infixl:70 " *: " => times
scoped infix:50 " ≤: " => below

theorem vp (t : Nat) (p q : P) : val t (p +: q) = val t p + val t q := by
  induction p generalizing q with
  | nil => exact (Nat.zero_add _).symm
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      change a+b+t*val t (p +: q) = a+t*val t p+(b+t*val t q)
      rw [ih]; poly

theorem vs (t a : Nat) (p : P) : val t (scale a p) = a*val t p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change a*b+t*val t (scale a p) = a*(b+t*val t p)
    rw [ih]; poly

theorem vm (t : Nat) (p q : P) : val t (p *: q) = val t p * val t q := by
  induction p with
  | nil => exact (Nat.zero_mul _).symm
  | cons a p ih =>
    rw [times,vp,vs,val,ih,val]; poly

theorem unpack {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl,rfl⟩

theorem vl (t : Nat) {p q : P} (h : (p ≤: q) = true) : val t p ≤ val t q := by
  induction p generalizing q with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    cases q with
    | nil =>
      obtain ⟨u,v⟩ := unpack h
      have z : a = 0 := of_decide_eq_true u
      change a+t*val t p ≤ 0
      rw [z,Nat.zero_add]
      exact Nat.mul_le_mul_left t (ih (q:=[]) v)
    | cons b q =>
      obtain ⟨u,v⟩ := unpack h
      exact Nat.add_le_add (of_decide_eq_true u) (Nat.mul_le_mul_left t (ih v))

def sameP (p q : P) := (p ≤: q) && (q ≤: p)
theorem ve (t : Nat) {p q : P} (h : sameP p q = true) : val t p = val t q :=
  Nat.le_antisymm (vl t (unpack h).1) (vl t (unpack h).2)

structure Strip where
  a : P
  b : P
  c : P
  k : P
  w : P

def Strip.B (s : Strip) := s.b +: [3]
def Strip.L (s : Strip) := s.B *: ((s.k +: [2]) *: (s.w +: [4]))
def Strip.H (s : Strip) := s.B *: ((s.a +: [3]) *: (s.c +: [3]))
def Strip.valid (s : Strip) (n l h : P) :=
  ([3] ≤: s.b) && ([3] ≤: s.k) && (s.k ≤: s.a) && (s.a ≤: s.c) &&
  sameP (s.k +: s.w) (s.a +: s.c) && (s.a +: s.c ≤: s.k *: s.k +: [1]) &&
  sameP (s.a +: s.b +: s.c +: [1]) n && (s.L ≤: l) && (h ≤: s.H)

theorem strip (t : Nat) {s : Strip} {n l h : P} (z : s.valid n l h = true) :
    3 ≤ val t s.B ∧ ∀ T, val t l ≤ T → T ≤ val t h →
      Good (val t s.B) T ∨ val t s.H ≤ T+2 → HasParameters (val t n) T := by
  obtain ⟨z,u⟩ := unpack z
  obtain ⟨z,v⟩ := unpack z
  obtain ⟨z,w⟩ := unpack z
  obtain ⟨z,x⟩ := unpack z
  obtain ⟨z,y⟩ := unpack z
  obtain ⟨z,c⟩ := unpack z
  obtain ⟨z,a⟩ := unpack z
  obtain ⟨b,k⟩ := unpack z
  have he := ve t w
  have hs := ve t y
  have hq := vl t x
  have lo := vl t v
  have hi := vl t u
  rw [vp,vp,vp] at he
  rw [vp,vp] at hs
  rw [vp,vp,vm] at hq
  unfold Strip.L Strip.B at lo
  unfold Strip.H Strip.B at hi
  rw [vm,vm,vp,vp,vp] at lo hi
  unfold Strip.H Strip.B
  rw [vm,vm,vp,vp,vp,← he]
  exact ⟨Nat.le_add_left _ _,fun T l' h' g => fixed_interval (vl t b) (vl t k) (vl t a)
    (vl t c) hs hq T (Nat.le_trans lo l') (Nat.le_trans h' hi) g⟩

theorem fits (t : Nat) {s : Strip} {n l h b : P} (z : s.valid n l h = true)
    (e : sameP s.B b = true) : Fits (val t n) (val t l) (val t h) (val t b) := by
  rw [← ve t e]
  exact fun T a c g => (strip t z).2 T a c (.inl g)

def Span (n l h : P) := ∀ t, Covers (val t n) (val t l) (val t h)

theorem group (n l h d : P) (s u v w : Strip)
    (z : s.valid n l h = true) (y : u.valid n l h = true)
    (x : v.valid n l h = true) (r : w.valid n l h = true)
    (e : sameP s.B ([2] *: d) = true)
    (f : sameP u.B (s.B +: [2]) = true)
    (g : sameP v.B (s.B +: [4]) = true)
    (i : sameP w.B (s.B +: [6]) = true)
    (j : ([48] *: (h +: [2]) +: [1] ≤: u.B *: v.B *: s.B *: w.B) = true) :
    Span n l h := by
  intro t
  have E := ve t e
  rw [vm] at E
  have J := vl t j
  rw [vp,vm,vp,vm,vm,vm,ve t f,ve t g,ve t i,vp,vp,vp] at J
  have U := fits t y f
  have V := fits t x g
  have W := fits t r i
  rw [vp] at U V W
  exact evenCover (Nat.le_trans (by decide : 1 ≤ 3) (strip t z).1) ⟨_,E⟩ J
    (fun T a c m => (strip t z).2 T a c (.inl m)) U V W

def Point (n x : P) := ∀ t, HasParameters (val t n) (val t x)

theorem hit (n x : P) (s : Strip) (q : P) (z : s.valid n x x = true)
    (lo : (s.B *: q ≤: x) = true)
    (hi : (x +: [3] ≤: s.B *: (q +: [1])) = true) : Point n x := by
  intro t
  have a := vl t lo
  have b := vl t hi
  rw [vm] at a
  rw [vp,vm,vp] at b
  exact (strip t z).2 _ (Nat.le_refl _) (Nat.le_refl _) (.inl
    ⟨between (Nat.succ_le_succ a) (Nat.le_trans (Nat.le_succ _) b),
      between (Nat.le_trans (Nat.succ_le_succ a) (Nat.le_succ _)) b⟩)

theorem tip (n x : P) (s : Strip) (z : s.valid n x x = true)
    (e : (s.H ≤: x +: [2]) = true) : Point n x := by
  intro t
  have a := vl t e
  rw [vp] at a
  exact (strip t z).2 _ (Nat.le_refl _) (Nat.le_refl _) (.inr a)

theorem block (n l h q : P) (s : Strip) {u v : P}
    (z : s.valid n l h = true) (a : (s.B *: q ≤: l) = true)
    (b : sameP h (s.B *: (q +: [1])) = true)
    (c : sameP (u +: [1]) h = true) (d : sameP (v +: [2]) h = true)
    (f : Point n u) (g : Point n v) : Span n l h := by
  intro t
  have A := vl t a
  have B := ve t b
  have C := ve t c
  have D := ve t d
  rw [vm] at A
  rw [vm,vp] at B
  rw [vp] at C D
  exact period (strip t z).1 (fun T x y m => (strip t z).2 T x y (.inl m))
    A B C D (f t) (g t)

theorem overlap {n l h a b : P} (x : Span n l a) (y : Span n b h)
    (z : (b ≤: a +: [1]) = true) : Span n l h := by
  intro t T lo hi
  cases Nat.lt_or_ge (val t a) T with
  | inr g => exact x t T lo g
  | inl g =>
    have m := vl t z
    rw [vp] at m
    exact y t T (Nat.le_trans m g) hi

/-! ## Row certificates

One certificate for each class n = r + 24t with 143 ≤ r ≤ 166 and t ≥ 0. Every
`rfl` checks a polynomial identity or coefficientwise inequality in t. -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem row143 : Span [143,24] [39327,19944,3384,192] [127500,60800,9664,512] := by
  have h0 := group [143,24] [39327,19944,3384,192] [55080,22470,2930,120] [49,8] ⟨[23,4],[95,16],[24,4],[7,1],[40,7]⟩ ⟨[22,4],[97,16],[23,4],[7,1],[38,7]⟩ ⟨[21,4],[99,16],[22,4],[7,1],[36,7]⟩ ⟨[20,4],[101,16],[21,4],[7,1],[34,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [143,24] [55080,22470,2930,120] [127000,60720,9664,512] [24,4] ⟨[48,8],[45,8],[49,8],[10,1],[87,15]⟩ ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ ⟨[46,8],[49,8],[47,8],[10,1],[83,15]⟩ ⟨[45,8],[51,8],[46,8],[10,1],[81,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [143,24] [127000,60720,9664,512] [127050,60728,9664,512] [2540,808,64] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ (u:=[127049,60728,9664,512]) (v:=[127048,60728,9664,512]) rfl rfl rfl rfl rfl
    (hit [143,24] [127049,60728,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2592,816,64] rfl rfl rfl)
    (hit [143,24] [127048,60728,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2592,816,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [143,24] [127050,60728,9664,512] [127100,60736,9664,512] [2541,808,64] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ (u:=[127099,60736,9664,512]) (v:=[127098,60736,9664,512]) rfl rfl rfl rfl rfl
    (hit [143,24] [127099,60736,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2593,816,64] rfl rfl rfl)
    (hit [143,24] [127098,60736,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2593,816,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [143,24] [127100,60736,9664,512] [127150,60744,9664,512] [2542,808,64] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ (u:=[127149,60744,9664,512]) (v:=[127148,60744,9664,512]) rfl rfl rfl rfl rfl
    (hit [143,24] [127149,60744,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2594,816,64] rfl rfl rfl)
    (hit [143,24] [127148,60744,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2594,816,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [143,24] [127150,60744,9664,512] [127200,60752,9664,512] [2543,808,64] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ (u:=[127199,60752,9664,512]) (v:=[127198,60752,9664,512]) rfl rfl rfl rfl rfl
    (hit [143,24] [127199,60752,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2595,816,64] rfl rfl rfl)
    (hit [143,24] [127198,60752,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2595,816,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [143,24] [127200,60752,9664,512] [127250,60760,9664,512] [2544,808,64] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ (u:=[127249,60760,9664,512]) (v:=[127248,60760,9664,512]) rfl rfl rfl rfl rfl
    (hit [143,24] [127249,60760,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2596,816,64] rfl rfl rfl)
    (hit [143,24] [127248,60760,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2596,816,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [143,24] [127250,60760,9664,512] [127300,60768,9664,512] [2545,808,64] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ (u:=[127299,60768,9664,512]) (v:=[127298,60768,9664,512]) rfl rfl rfl rfl rfl
    (hit [143,24] [127299,60768,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2597,816,64] rfl rfl rfl)
    (hit [143,24] [127298,60768,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2597,816,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [143,24] [127300,60768,9664,512] [127350,60776,9664,512] [2546,808,64] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ (u:=[127349,60776,9664,512]) (v:=[127348,60776,9664,512]) rfl rfl rfl rfl rfl
    (hit [143,24] [127349,60776,9664,512] ⟨[47,8],[48,8],[47,8],[10,1],[84,15]⟩ [2497,800,64] rfl rfl rfl)
    (hit [143,24] [127348,60776,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ [2598,816,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [143,24] [127350,60776,9664,512] [127400,60784,9664,512] [2547,808,64] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ (u:=[127399,60784,9664,512]) (v:=[127398,60784,9664,512]) rfl rfl rfl rfl rfl
    (hit [143,24] [127399,60784,9664,512] ⟨[47,8],[48,8],[47,8],[10,1],[84,15]⟩ [2498,800,64] rfl rfl rfl)
    (hit [143,24] [127398,60784,9664,512] ⟨[47,8],[48,8],[47,8],[10,1],[84,15]⟩ [2498,800,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [143,24] [127400,60784,9664,512] [127450,60792,9664,512] [2548,808,64] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ (u:=[127449,60792,9664,512]) (v:=[127448,60792,9664,512]) rfl rfl rfl rfl rfl
    (tip [143,24] [127449,60792,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ rfl rfl)
    (tip [143,24] [127448,60792,9664,512] ⟨[48,8],[46,8],[48,8],[10,1],[86,15]⟩ rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [143,24] [127450,60792,9664,512] [127500,60800,9664,512] [2549,808,64] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ (u:=[127499,60800,9664,512]) (v:=[127498,60800,9664,512]) rfl rfl rfl rfl rfl
    (tip [143,24] [127499,60800,9664,512] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ rfl rfl)
    (tip [143,24] [127498,60800,9664,512] ⟨[47,8],[47,8],[48,8],[10,1],[85,15]⟩ rfl rfl)
  have c11 := overlap c10 h11 rfl
  exact c11

theorem row144 : Span [144,24] [38982,20040,3408,192] [130050,61608,9728,512] := by
  have h0 := group [144,24] [38982,20040,3408,192] [55728,22620,2938,120] [50,8] ⟨[23,4],[97,16],[23,4],[7,1],[39,7]⟩ ⟨[22,4],[99,16],[22,4],[7,1],[37,7]⟩ ⟨[21,4],[101,16],[21,4],[7,1],[35,7]⟩ ⟨[20,4],[103,16],[20,4],[7,1],[33,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [144,24] [55728,22620,2938,120] [129642,61544,9728,512] [24,4] ⟨[49,8],[45,8],[49,8],[10,1],[88,15]⟩ ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ ⟨[47,8],[49,8],[47,8],[10,1],[84,15]⟩ ⟨[46,8],[51,8],[46,8],[10,1],[82,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [144,24] [129642,61544,9728,512] [129693,61552,9728,512] [2542,808,64] ⟨[47,8],[48,8],[48,8],[10,1],[85,15]⟩ (u:=[129692,61552,9728,512]) (v:=[129691,61552,9728,512]) rfl rfl rfl rfl rfl
    (hit [144,24] [129692,61552,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2593,816,64] rfl rfl rfl)
    (hit [144,24] [129691,61552,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2593,816,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [144,24] [129693,61552,9728,512] [129744,61560,9728,512] [2543,808,64] ⟨[47,8],[48,8],[48,8],[10,1],[85,15]⟩ (u:=[129743,61560,9728,512]) (v:=[129742,61560,9728,512]) rfl rfl rfl rfl rfl
    (hit [144,24] [129743,61560,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2594,816,64] rfl rfl rfl)
    (hit [144,24] [129742,61560,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2594,816,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [144,24] [129744,61560,9728,512] [129795,61568,9728,512] [2544,808,64] ⟨[47,8],[48,8],[48,8],[10,1],[85,15]⟩ (u:=[129794,61568,9728,512]) (v:=[129793,61568,9728,512]) rfl rfl rfl rfl rfl
    (hit [144,24] [129794,61568,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2595,816,64] rfl rfl rfl)
    (hit [144,24] [129793,61568,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2595,816,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [144,24] [129795,61568,9728,512] [129846,61576,9728,512] [2545,808,64] ⟨[47,8],[48,8],[48,8],[10,1],[85,15]⟩ (u:=[129845,61576,9728,512]) (v:=[129844,61576,9728,512]) rfl rfl rfl rfl rfl
    (hit [144,24] [129845,61576,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2596,816,64] rfl rfl rfl)
    (hit [144,24] [129844,61576,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2596,816,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [144,24] [129846,61576,9728,512] [129897,61584,9728,512] [2546,808,64] ⟨[47,8],[48,8],[48,8],[10,1],[85,15]⟩ (u:=[129896,61584,9728,512]) (v:=[129895,61584,9728,512]) rfl rfl rfl rfl rfl
    (hit [144,24] [129896,61584,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2597,816,64] rfl rfl rfl)
    (hit [144,24] [129895,61584,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2597,816,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [144,24] [129897,61584,9728,512] [129948,61592,9728,512] [2547,808,64] ⟨[47,8],[48,8],[48,8],[10,1],[85,15]⟩ (u:=[129947,61592,9728,512]) (v:=[129946,61592,9728,512]) rfl rfl rfl rfl rfl
    (hit [144,24] [129947,61592,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2598,816,64] rfl rfl rfl)
    (hit [144,24] [129946,61592,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2598,816,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [144,24] [129948,61592,9728,512] [129999,61600,9728,512] [2548,808,64] ⟨[47,8],[48,8],[48,8],[10,1],[85,15]⟩ (u:=[129998,61600,9728,512]) (v:=[129997,61600,9728,512]) rfl rfl rfl rfl rfl
    (tip [144,24] [129998,61600,9728,512] ⟨[47,8],[49,8],[47,8],[10,1],[84,15]⟩ rfl rfl)
    (hit [144,24] [129997,61600,9728,512] ⟨[48,8],[47,8],[48,8],[10,1],[86,15]⟩ [2599,816,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [144,24] [129999,61600,9728,512] [130050,61608,9728,512] [2549,808,64] ⟨[47,8],[48,8],[48,8],[10,1],[85,15]⟩ (u:=[130049,61608,9728,512]) (v:=[130048,61608,9728,512]) rfl rfl rfl rfl rfl
    (tip [144,24] [130049,61608,9728,512] ⟨[47,8],[48,8],[48,8],[10,1],[85,15]⟩ rfl rfl)
    (tip [144,24] [130048,61608,9728,512] ⟨[47,8],[48,8],[48,8],[10,1],[85,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  exact c9

theorem row145 : Span [145,24] [39999,20352,3432,192] [132651,62424,9792,512] := by
  have h0 := group [145,24] [39999,20352,3432,192] [56376,22770,2946,120] [50,8] ⟨[23,4],[97,16],[24,4],[7,1],[40,7]⟩ ⟨[22,4],[99,16],[23,4],[7,1],[38,7]⟩ ⟨[21,4],[101,16],[22,4],[7,1],[36,7]⟩ ⟨[20,4],[103,16],[21,4],[7,1],[34,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [145,24] [56376,22770,2946,120] [132243,62360,9792,512] [24,4] ⟨[49,8],[45,8],[50,8],[10,1],[89,15]⟩ ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ ⟨[47,8],[49,8],[48,8],[10,1],[85,15]⟩ ⟨[46,8],[51,8],[47,8],[10,1],[83,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [145,24] [132243,62360,9792,512] [132294,62368,9792,512] [2593,816,64] ⟨[48,8],[48,8],[48,8],[10,1],[86,15]⟩ (u:=[132293,62368,9792,512]) (v:=[132292,62368,9792,512]) rfl rfl rfl rfl rfl
    (hit [145,24] [132293,62368,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ [2645,824,64] rfl rfl rfl)
    (hit [145,24] [132292,62368,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ [2645,824,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [145,24] [132294,62368,9792,512] [132345,62376,9792,512] [2594,816,64] ⟨[48,8],[48,8],[48,8],[10,1],[86,15]⟩ (u:=[132344,62376,9792,512]) (v:=[132343,62376,9792,512]) rfl rfl rfl rfl rfl
    (hit [145,24] [132344,62376,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ [2646,824,64] rfl rfl rfl)
    (hit [145,24] [132343,62376,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ [2646,824,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [145,24] [132345,62376,9792,512] [132396,62384,9792,512] [2595,816,64] ⟨[48,8],[48,8],[48,8],[10,1],[86,15]⟩ (u:=[132395,62384,9792,512]) (v:=[132394,62384,9792,512]) rfl rfl rfl rfl rfl
    (hit [145,24] [132395,62384,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ [2647,824,64] rfl rfl rfl)
    (hit [145,24] [132394,62384,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ [2647,824,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [145,24] [132396,62384,9792,512] [132447,62392,9792,512] [2596,816,64] ⟨[48,8],[48,8],[48,8],[10,1],[86,15]⟩ (u:=[132446,62392,9792,512]) (v:=[132445,62392,9792,512]) rfl rfl rfl rfl rfl
    (hit [145,24] [132446,62392,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ [2648,824,64] rfl rfl rfl)
    (hit [145,24] [132445,62392,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ [2648,824,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [145,24] [132447,62392,9792,512] [132498,62400,9792,512] [2597,816,64] ⟨[48,8],[48,8],[48,8],[10,1],[86,15]⟩ (u:=[132497,62400,9792,512]) (v:=[132496,62400,9792,512]) rfl rfl rfl rfl rfl
    (hit [145,24] [132497,62400,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ [2649,824,64] rfl rfl rfl)
    (hit [145,24] [132496,62400,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ [2649,824,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [145,24] [132498,62400,9792,512] [132549,62408,9792,512] [2598,816,64] ⟨[48,8],[48,8],[48,8],[10,1],[86,15]⟩ (u:=[132548,62408,9792,512]) (v:=[132547,62408,9792,512]) rfl rfl rfl rfl rfl
    (hit [145,24] [132548,62408,9792,512] ⟨[47,8],[49,8],[48,8],[10,1],[85,15]⟩ [2549,808,64] rfl rfl rfl)
    (hit [145,24] [132547,62408,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ [2650,824,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [145,24] [132549,62408,9792,512] [132600,62416,9792,512] [2599,816,64] ⟨[48,8],[48,8],[48,8],[10,1],[86,15]⟩ (u:=[132599,62416,9792,512]) (v:=[132598,62416,9792,512]) rfl rfl rfl rfl rfl
    (tip [145,24] [132599,62416,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ rfl rfl)
    (tip [145,24] [132598,62416,9792,512] ⟨[48,8],[47,8],[49,8],[10,1],[87,15]⟩ rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [145,24] [132600,62416,9792,512] [132651,62424,9792,512] [2600,816,64] ⟨[48,8],[48,8],[48,8],[10,1],[86,15]⟩ (u:=[132650,62424,9792,512]) (v:=[132649,62424,9792,512]) rfl rfl rfl rfl rfl
    (tip [145,24] [132650,62424,9792,512] ⟨[48,8],[48,8],[48,8],[10,1],[86,15]⟩ rfl rfl)
    (tip [145,24] [132649,62424,9792,512] ⟨[48,8],[48,8],[48,8],[10,1],[86,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  exact c9

theorem row146 : Span [146,24] [41016,20664,3456,192] [135252,63240,9856,512] := by
  have h0 := group [146,24] [41016,20664,3456,192] [57024,22920,2954,120] [50,8] ⟨[24,4],[97,16],[24,4],[7,1],[41,7]⟩ ⟨[23,4],[99,16],[23,4],[7,1],[39,7]⟩ ⟨[22,4],[101,16],[22,4],[7,1],[37,7]⟩ ⟨[21,4],[103,16],[21,4],[7,1],[35,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [146,24] [57024,22920,2954,120] [134793,63168,9856,512] [24,4] ⟨[50,8],[45,8],[50,8],[10,1],[90,15]⟩ ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ ⟨[48,8],[49,8],[48,8],[10,1],[86,15]⟩ ⟨[47,8],[51,8],[47,8],[10,1],[84,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [146,24] [134793,63168,9856,512] [134844,63176,9856,512] [2643,824,64] ⟨[48,8],[48,8],[49,8],[10,1],[87,15]⟩ (u:=[134843,63176,9856,512]) (v:=[134842,63176,9856,512]) rfl rfl rfl rfl rfl
    (hit [146,24] [134843,63176,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ [2696,832,64] rfl rfl rfl)
    (hit [146,24] [134842,63176,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ [2696,832,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [146,24] [134844,63176,9856,512] [134895,63184,9856,512] [2644,824,64] ⟨[48,8],[48,8],[49,8],[10,1],[87,15]⟩ (u:=[134894,63184,9856,512]) (v:=[134893,63184,9856,512]) rfl rfl rfl rfl rfl
    (hit [146,24] [134894,63184,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ [2697,832,64] rfl rfl rfl)
    (hit [146,24] [134893,63184,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ [2697,832,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [146,24] [134895,63184,9856,512] [134946,63192,9856,512] [2645,824,64] ⟨[48,8],[48,8],[49,8],[10,1],[87,15]⟩ (u:=[134945,63192,9856,512]) (v:=[134944,63192,9856,512]) rfl rfl rfl rfl rfl
    (hit [146,24] [134945,63192,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ [2698,832,64] rfl rfl rfl)
    (hit [146,24] [134944,63192,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ [2698,832,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [146,24] [134946,63192,9856,512] [134997,63200,9856,512] [2646,824,64] ⟨[48,8],[48,8],[49,8],[10,1],[87,15]⟩ (u:=[134996,63200,9856,512]) (v:=[134995,63200,9856,512]) rfl rfl rfl rfl rfl
    (hit [146,24] [134996,63200,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ [2699,832,64] rfl rfl rfl)
    (hit [146,24] [134995,63200,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ [2699,832,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [146,24] [134997,63200,9856,512] [135048,63208,9856,512] [2647,824,64] ⟨[48,8],[48,8],[49,8],[10,1],[87,15]⟩ (u:=[135047,63208,9856,512]) (v:=[135046,63208,9856,512]) rfl rfl rfl rfl rfl
    (hit [146,24] [135047,63208,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ [2700,832,64] rfl rfl rfl)
    (hit [146,24] [135046,63208,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ [2700,832,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [146,24] [135048,63208,9856,512] [135099,63216,9856,512] [2648,824,64] ⟨[48,8],[48,8],[49,8],[10,1],[87,15]⟩ (u:=[135098,63216,9856,512]) (v:=[135097,63216,9856,512]) rfl rfl rfl rfl rfl
    (hit [146,24] [135098,63216,9856,512] ⟨[48,8],[49,8],[48,8],[10,1],[86,15]⟩ [2598,816,64] rfl rfl rfl)
    (hit [146,24] [135097,63216,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ [2701,832,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [146,24] [135099,63216,9856,512] [135150,63224,9856,512] [2649,824,64] ⟨[48,8],[48,8],[49,8],[10,1],[87,15]⟩ (u:=[135149,63224,9856,512]) (v:=[135148,63224,9856,512]) rfl rfl rfl rfl rfl
    (hit [146,24] [135149,63224,9856,512] ⟨[48,8],[49,8],[48,8],[10,1],[86,15]⟩ [2599,816,64] rfl rfl rfl)
    (hit [146,24] [135148,63224,9856,512] ⟨[48,8],[49,8],[48,8],[10,1],[86,15]⟩ [2599,816,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [146,24] [135150,63224,9856,512] [135201,63232,9856,512] [2650,824,64] ⟨[48,8],[48,8],[49,8],[10,1],[87,15]⟩ (u:=[135200,63232,9856,512]) (v:=[135199,63232,9856,512]) rfl rfl rfl rfl rfl
    (tip [146,24] [135200,63232,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ rfl rfl)
    (tip [146,24] [135199,63232,9856,512] ⟨[49,8],[47,8],[49,8],[10,1],[88,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [146,24] [135201,63232,9856,512] [135252,63240,9856,512] [2651,824,64] ⟨[48,8],[48,8],[49,8],[10,1],[87,15]⟩ (u:=[135251,63240,9856,512]) (v:=[135250,63240,9856,512]) rfl rfl rfl rfl rfl
    (tip [146,24] [135251,63240,9856,512] ⟨[48,8],[48,8],[49,8],[10,1],[87,15]⟩ rfl rfl)
    (tip [146,24] [135250,63240,9856,512] ⟨[48,8],[48,8],[49,8],[10,1],[87,15]⟩ rfl rfl)
  have c10 := overlap c9 h10 rfl
  exact c10

theorem row147 : Span [147,24] [42033,20976,3480,192] [137904,64064,9920,512] := by
  have h0 := group [147,24] [42033,20976,3480,192] [57672,23070,2962,120] [50,8] ⟨[24,4],[97,16],[25,4],[7,1],[42,7]⟩ ⟨[23,4],[99,16],[24,4],[7,1],[40,7]⟩ ⟨[22,4],[101,16],[23,4],[7,1],[38,7]⟩ ⟨[21,4],[103,16],[22,4],[7,1],[36,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [147,24] [57672,23070,2962,120] [137332,63976,9920,512] [24,4] ⟨[50,8],[45,8],[51,8],[10,1],[91,15]⟩ ⟨[49,8],[47,8],[50,8],[10,1],[89,15]⟩ ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ ⟨[47,8],[51,8],[48,8],[10,1],[85,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [147,24] [137332,63976,9920,512] [137384,63984,9920,512] [2641,824,64] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ (u:=[137383,63984,9920,512]) (v:=[137382,63984,9920,512]) rfl rfl rfl rfl rfl
    (hit [147,24] [137383,63984,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2693,832,64] rfl rfl rfl)
    (hit [147,24] [137382,63984,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2693,832,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [147,24] [137384,63984,9920,512] [137436,63992,9920,512] [2642,824,64] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ (u:=[137435,63992,9920,512]) (v:=[137434,63992,9920,512]) rfl rfl rfl rfl rfl
    (hit [147,24] [137435,63992,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2694,832,64] rfl rfl rfl)
    (hit [147,24] [137434,63992,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2694,832,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [147,24] [137436,63992,9920,512] [137488,64000,9920,512] [2643,824,64] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ (u:=[137487,64000,9920,512]) (v:=[137486,64000,9920,512]) rfl rfl rfl rfl rfl
    (hit [147,24] [137487,64000,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2695,832,64] rfl rfl rfl)
    (hit [147,24] [137486,64000,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2695,832,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [147,24] [137488,64000,9920,512] [137540,64008,9920,512] [2644,824,64] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ (u:=[137539,64008,9920,512]) (v:=[137538,64008,9920,512]) rfl rfl rfl rfl rfl
    (hit [147,24] [137539,64008,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2696,832,64] rfl rfl rfl)
    (hit [147,24] [137538,64008,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2696,832,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [147,24] [137540,64008,9920,512] [137592,64016,9920,512] [2645,824,64] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ (u:=[137591,64016,9920,512]) (v:=[137590,64016,9920,512]) rfl rfl rfl rfl rfl
    (hit [147,24] [137591,64016,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2697,832,64] rfl rfl rfl)
    (hit [147,24] [137590,64016,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2697,832,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [147,24] [137592,64016,9920,512] [137644,64024,9920,512] [2646,824,64] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ (u:=[137643,64024,9920,512]) (v:=[137642,64024,9920,512]) rfl rfl rfl rfl rfl
    (hit [147,24] [137643,64024,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2698,832,64] rfl rfl rfl)
    (hit [147,24] [137642,64024,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2698,832,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [147,24] [137644,64024,9920,512] [137696,64032,9920,512] [2647,824,64] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ (u:=[137695,64032,9920,512]) (v:=[137694,64032,9920,512]) rfl rfl rfl rfl rfl
    (hit [147,24] [137695,64032,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2699,832,64] rfl rfl rfl)
    (hit [147,24] [137694,64032,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2699,832,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [147,24] [137696,64032,9920,512] [137748,64040,9920,512] [2648,824,64] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ (u:=[137747,64040,9920,512]) (v:=[137746,64040,9920,512]) rfl rfl rfl rfl rfl
    (hit [147,24] [137747,64040,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2700,832,64] rfl rfl rfl)
    (hit [147,24] [137746,64040,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2700,832,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [147,24] [137748,64040,9920,512] [137800,64048,9920,512] [2649,824,64] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ (u:=[137799,64048,9920,512]) (v:=[137798,64048,9920,512]) rfl rfl rfl rfl rfl
    (hit [147,24] [137799,64048,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2701,832,64] rfl rfl rfl)
    (hit [147,24] [137798,64048,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2701,832,64] rfl rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [147,24] [137800,64048,9920,512] [137852,64056,9920,512] [2650,824,64] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ (u:=[137851,64056,9920,512]) (v:=[137850,64056,9920,512]) rfl rfl rfl rfl rfl
    (tip [147,24] [137851,64056,9920,512] ⟨[48,8],[50,8],[48,8],[10,1],[86,15]⟩ rfl rfl)
    (hit [147,24] [137850,64056,9920,512] ⟨[49,8],[48,8],[49,8],[10,1],[88,15]⟩ [2702,832,64] rfl rfl rfl)
  have c11 := overlap c10 h11 rfl
  have h12 := block [147,24] [137852,64056,9920,512] [137904,64064,9920,512] [2651,824,64] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ (u:=[137903,64064,9920,512]) (v:=[137902,64064,9920,512]) rfl rfl rfl rfl rfl
    (tip [147,24] [137903,64064,9920,512] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ rfl rfl)
    (tip [147,24] [137902,64064,9920,512] ⟨[48,8],[49,8],[49,8],[10,1],[87,15]⟩ rfl rfl)
  have c12 := overlap c11 h12 rfl
  exact c12

theorem row148 : Span [148,24] [43050,21288,3504,192] [140608,64896,9984,512] := by
  have h0 := group [148,24] [43050,21288,3504,192] [59136,23456,2984,120] [50,8] ⟨[25,4],[97,16],[25,4],[7,1],[43,7]⟩ ⟨[24,4],[99,16],[24,4],[7,1],[41,7]⟩ ⟨[23,4],[101,16],[23,4],[7,1],[39,7]⟩ ⟨[22,4],[103,16],[22,4],[7,1],[37,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [148,24] [59136,23456,2984,120] [139984,64800,9984,512] [25,4] ⟨[50,8],[47,8],[50,8],[10,1],[90,15]⟩ ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ ⟨[48,8],[51,8],[48,8],[10,1],[86,15]⟩ ⟨[47,8],[53,8],[47,8],[10,1],[84,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [148,24] [139984,64800,9984,512] [140036,64808,9984,512] [2692,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140035,64808,9984,512]) (v:=[140034,64808,9984,512]) rfl rfl rfl rfl rfl
    (hit [148,24] [140035,64808,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2745,840,64] rfl rfl rfl)
    (hit [148,24] [140034,64808,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2745,840,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [148,24] [140036,64808,9984,512] [140088,64816,9984,512] [2693,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140087,64816,9984,512]) (v:=[140086,64816,9984,512]) rfl rfl rfl rfl rfl
    (hit [148,24] [140087,64816,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2746,840,64] rfl rfl rfl)
    (hit [148,24] [140086,64816,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2746,840,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [148,24] [140088,64816,9984,512] [140140,64824,9984,512] [2694,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140139,64824,9984,512]) (v:=[140138,64824,9984,512]) rfl rfl rfl rfl rfl
    (hit [148,24] [140139,64824,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2747,840,64] rfl rfl rfl)
    (hit [148,24] [140138,64824,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2747,840,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [148,24] [140140,64824,9984,512] [140192,64832,9984,512] [2695,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140191,64832,9984,512]) (v:=[140190,64832,9984,512]) rfl rfl rfl rfl rfl
    (hit [148,24] [140191,64832,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2748,840,64] rfl rfl rfl)
    (hit [148,24] [140190,64832,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2748,840,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [148,24] [140192,64832,9984,512] [140244,64840,9984,512] [2696,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140243,64840,9984,512]) (v:=[140242,64840,9984,512]) rfl rfl rfl rfl rfl
    (hit [148,24] [140243,64840,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2749,840,64] rfl rfl rfl)
    (hit [148,24] [140242,64840,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2749,840,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [148,24] [140244,64840,9984,512] [140296,64848,9984,512] [2697,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140295,64848,9984,512]) (v:=[140294,64848,9984,512]) rfl rfl rfl rfl rfl
    (hit [148,24] [140295,64848,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2750,840,64] rfl rfl rfl)
    (hit [148,24] [140294,64848,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2750,840,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [148,24] [140296,64848,9984,512] [140348,64856,9984,512] [2698,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140347,64856,9984,512]) (v:=[140346,64856,9984,512]) rfl rfl rfl rfl rfl
    (hit [148,24] [140347,64856,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2751,840,64] rfl rfl rfl)
    (hit [148,24] [140346,64856,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2751,840,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [148,24] [140348,64856,9984,512] [140400,64864,9984,512] [2699,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140399,64864,9984,512]) (v:=[140398,64864,9984,512]) rfl rfl rfl rfl rfl
    (hit [148,24] [140399,64864,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2752,840,64] rfl rfl rfl)
    (hit [148,24] [140398,64864,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2752,840,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [148,24] [140400,64864,9984,512] [140452,64872,9984,512] [2700,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140451,64872,9984,512]) (v:=[140450,64872,9984,512]) rfl rfl rfl rfl rfl
    (hit [148,24] [140451,64872,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2753,840,64] rfl rfl rfl)
    (hit [148,24] [140450,64872,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2753,840,64] rfl rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [148,24] [140452,64872,9984,512] [140504,64880,9984,512] [2701,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140503,64880,9984,512]) (v:=[140502,64880,9984,512]) rfl rfl rfl rfl rfl
    (hit [148,24] [140503,64880,9984,512] ⟨[48,8],[50,8],[49,8],[10,1],[87,15]⟩ [2651,824,64] rfl rfl rfl)
    (hit [148,24] [140502,64880,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ [2754,840,64] rfl rfl rfl)
  have c11 := overlap c10 h11 rfl
  have h12 := block [148,24] [140504,64880,9984,512] [140556,64888,9984,512] [2702,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140555,64888,9984,512]) (v:=[140554,64888,9984,512]) rfl rfl rfl rfl rfl
    (tip [148,24] [140555,64888,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ rfl rfl)
    (tip [148,24] [140554,64888,9984,512] ⟨[49,8],[48,8],[50,8],[10,1],[89,15]⟩ rfl rfl)
  have c12 := overlap c11 h12 rfl
  have h13 := block [148,24] [140556,64888,9984,512] [140608,64896,9984,512] [2703,832,64] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ (u:=[140607,64896,9984,512]) (v:=[140606,64896,9984,512]) rfl rfl rfl rfl rfl
    (tip [148,24] [140607,64896,9984,512] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ rfl rfl)
    (tip [148,24] [140606,64896,9984,512] ⟨[49,8],[49,8],[49,8],[10,1],[88,15]⟩ rfl rfl)
  have c13 := overlap c12 h13 rfl
  exact c13

theorem row149 : Span [149,24] [44067,21600,3528,192] [143312,65728,10048,512] := by
  have h0 := group [149,24] [44067,21600,3528,192] [59808,23608,2992,120] [51,8] ⟨[24,4],[99,16],[25,4],[7,1],[42,7]⟩ ⟨[23,4],[101,16],[24,4],[7,1],[40,7]⟩ ⟨[22,4],[103,16],[23,4],[7,1],[38,7]⟩ ⟨[21,4],[105,16],[22,4],[7,1],[36,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [149,24] [59808,23608,2992,120] [142792,65648,10048,512] [25,4] ⟨[50,8],[47,8],[51,8],[10,1],[91,15]⟩ ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ ⟨[48,8],[51,8],[49,8],[10,1],[87,15]⟩ ⟨[47,8],[53,8],[48,8],[10,1],[85,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [149,24] [142792,65648,10048,512] [142844,65656,10048,512] [2746,840,64] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ (u:=[142843,65656,10048,512]) (v:=[142842,65656,10048,512]) rfl rfl rfl rfl rfl
    (hit [149,24] [142843,65656,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2800,848,64] rfl rfl rfl)
    (hit [149,24] [142842,65656,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2800,848,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [149,24] [142844,65656,10048,512] [142896,65664,10048,512] [2747,840,64] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ (u:=[142895,65664,10048,512]) (v:=[142894,65664,10048,512]) rfl rfl rfl rfl rfl
    (hit [149,24] [142895,65664,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2801,848,64] rfl rfl rfl)
    (hit [149,24] [142894,65664,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2801,848,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [149,24] [142896,65664,10048,512] [142948,65672,10048,512] [2748,840,64] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ (u:=[142947,65672,10048,512]) (v:=[142946,65672,10048,512]) rfl rfl rfl rfl rfl
    (hit [149,24] [142947,65672,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2802,848,64] rfl rfl rfl)
    (hit [149,24] [142946,65672,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2802,848,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [149,24] [142948,65672,10048,512] [143000,65680,10048,512] [2749,840,64] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ (u:=[142999,65680,10048,512]) (v:=[142998,65680,10048,512]) rfl rfl rfl rfl rfl
    (hit [149,24] [142999,65680,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2803,848,64] rfl rfl rfl)
    (hit [149,24] [142998,65680,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2803,848,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [149,24] [143000,65680,10048,512] [143052,65688,10048,512] [2750,840,64] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ (u:=[143051,65688,10048,512]) (v:=[143050,65688,10048,512]) rfl rfl rfl rfl rfl
    (hit [149,24] [143051,65688,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2804,848,64] rfl rfl rfl)
    (hit [149,24] [143050,65688,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2804,848,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [149,24] [143052,65688,10048,512] [143104,65696,10048,512] [2751,840,64] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ (u:=[143103,65696,10048,512]) (v:=[143102,65696,10048,512]) rfl rfl rfl rfl rfl
    (hit [149,24] [143103,65696,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2805,848,64] rfl rfl rfl)
    (hit [149,24] [143102,65696,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2805,848,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [149,24] [143104,65696,10048,512] [143156,65704,10048,512] [2752,840,64] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ (u:=[143155,65704,10048,512]) (v:=[143154,65704,10048,512]) rfl rfl rfl rfl rfl
    (hit [149,24] [143155,65704,10048,512] ⟨[49,8],[50,8],[49,8],[10,1],[88,15]⟩ [2701,832,64] rfl rfl rfl)
    (hit [149,24] [143154,65704,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ [2806,848,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [149,24] [143156,65704,10048,512] [143208,65712,10048,512] [2753,840,64] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ (u:=[143207,65712,10048,512]) (v:=[143206,65712,10048,512]) rfl rfl rfl rfl rfl
    (hit [149,24] [143207,65712,10048,512] ⟨[49,8],[50,8],[49,8],[10,1],[88,15]⟩ [2702,832,64] rfl rfl rfl)
    (hit [149,24] [143206,65712,10048,512] ⟨[49,8],[50,8],[49,8],[10,1],[88,15]⟩ [2702,832,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [149,24] [143208,65712,10048,512] [143260,65720,10048,512] [2754,840,64] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ (u:=[143259,65720,10048,512]) (v:=[143258,65720,10048,512]) rfl rfl rfl rfl rfl
    (tip [149,24] [143259,65720,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ rfl rfl)
    (tip [149,24] [143258,65720,10048,512] ⟨[50,8],[48,8],[50,8],[10,1],[90,15]⟩ rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [149,24] [143260,65720,10048,512] [143312,65728,10048,512] [2755,840,64] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ (u:=[143311,65728,10048,512]) (v:=[143310,65728,10048,512]) rfl rfl rfl rfl rfl
    (tip [149,24] [143311,65728,10048,512] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ rfl rfl)
    (tip [149,24] [143310,65728,10048,512] ⟨[49,8],[49,8],[50,8],[10,1],[89,15]⟩ rfl rfl)
  have c11 := overlap c10 h11 rfl
  exact c11

theorem row150 : Span [150,24] [45084,21912,3552,192] [146068,66568,10112,512] := by
  have h0 := group [150,24] [45084,21912,3552,192] [61750,24380,3070,120] [51,8] ⟨[25,4],[99,16],[25,4],[7,1],[43,7]⟩ ⟨[24,4],[101,16],[24,4],[7,1],[41,7]⟩ ⟨[23,4],[103,16],[23,4],[7,1],[39,7]⟩ ⟨[22,4],[105,16],[22,4],[7,1],[37,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [150,24] [61750,24380,3070,120] [145644,66504,10112,512] [25,4] ⟨[51,8],[47,8],[51,8],[11,1],[91,15]⟩ ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ ⟨[49,8],[51,8],[49,8],[10,1],[88,15]⟩ ⟨[48,8],[53,8],[48,8],[10,1],[86,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [150,24] [145644,66504,10112,512] [145697,66512,10112,512] [2748,840,64] ⟨[49,8],[50,8],[50,8],[10,1],[89,15]⟩ (u:=[145696,66512,10112,512]) (v:=[145695,66512,10112,512]) rfl rfl rfl rfl rfl
    (hit [150,24] [145696,66512,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2801,848,64] rfl rfl rfl)
    (hit [150,24] [145695,66512,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2801,848,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [150,24] [145697,66512,10112,512] [145750,66520,10112,512] [2749,840,64] ⟨[49,8],[50,8],[50,8],[10,1],[89,15]⟩ (u:=[145749,66520,10112,512]) (v:=[145748,66520,10112,512]) rfl rfl rfl rfl rfl
    (hit [150,24] [145749,66520,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2802,848,64] rfl rfl rfl)
    (hit [150,24] [145748,66520,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2802,848,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [150,24] [145750,66520,10112,512] [145803,66528,10112,512] [2750,840,64] ⟨[49,8],[50,8],[50,8],[10,1],[89,15]⟩ (u:=[145802,66528,10112,512]) (v:=[145801,66528,10112,512]) rfl rfl rfl rfl rfl
    (hit [150,24] [145802,66528,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2803,848,64] rfl rfl rfl)
    (hit [150,24] [145801,66528,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2803,848,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [150,24] [145803,66528,10112,512] [145856,66536,10112,512] [2751,840,64] ⟨[49,8],[50,8],[50,8],[10,1],[89,15]⟩ (u:=[145855,66536,10112,512]) (v:=[145854,66536,10112,512]) rfl rfl rfl rfl rfl
    (hit [150,24] [145855,66536,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2804,848,64] rfl rfl rfl)
    (hit [150,24] [145854,66536,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2804,848,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [150,24] [145856,66536,10112,512] [145909,66544,10112,512] [2752,840,64] ⟨[49,8],[50,8],[50,8],[10,1],[89,15]⟩ (u:=[145908,66544,10112,512]) (v:=[145907,66544,10112,512]) rfl rfl rfl rfl rfl
    (hit [150,24] [145908,66544,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2805,848,64] rfl rfl rfl)
    (hit [150,24] [145907,66544,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2805,848,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [150,24] [145909,66544,10112,512] [145962,66552,10112,512] [2753,840,64] ⟨[49,8],[50,8],[50,8],[10,1],[89,15]⟩ (u:=[145961,66552,10112,512]) (v:=[145960,66552,10112,512]) rfl rfl rfl rfl rfl
    (hit [150,24] [145961,66552,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2806,848,64] rfl rfl rfl)
    (hit [150,24] [145960,66552,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2806,848,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [150,24] [145962,66552,10112,512] [146015,66560,10112,512] [2754,840,64] ⟨[49,8],[50,8],[50,8],[10,1],[89,15]⟩ (u:=[146014,66560,10112,512]) (v:=[146013,66560,10112,512]) rfl rfl rfl rfl rfl
    (tip [150,24] [146014,66560,10112,512] ⟨[49,8],[51,8],[49,8],[10,1],[88,15]⟩ rfl rfl)
    (hit [150,24] [146013,66560,10112,512] ⟨[50,8],[49,8],[50,8],[10,1],[90,15]⟩ [2807,848,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [150,24] [146015,66560,10112,512] [146068,66568,10112,512] [2755,840,64] ⟨[49,8],[50,8],[50,8],[10,1],[89,15]⟩ (u:=[146067,66568,10112,512]) (v:=[146066,66568,10112,512]) rfl rfl rfl rfl rfl
    (tip [150,24] [146067,66568,10112,512] ⟨[49,8],[50,8],[50,8],[10,1],[89,15]⟩ rfl rfl)
    (tip [150,24] [146066,66568,10112,512] ⟨[49,8],[50,8],[50,8],[10,1],[89,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  exact c9

theorem row151 : Span [151,24] [46101,22224,3576,192] [148877,67416,10176,512] := by
  have h0 := group [151,24] [46101,22224,3576,192] [62400,24534,3078,120] [52,8] ⟨[24,4],[101,16],[25,4],[7,1],[42,7]⟩ ⟨[23,4],[103,16],[24,4],[7,1],[40,7]⟩ ⟨[22,4],[105,16],[23,4],[7,1],[38,7]⟩ ⟨[21,4],[107,16],[22,4],[7,1],[36,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [151,24] [62400,24534,3078,120] [148453,67352,10176,512] [25,4] ⟨[51,8],[47,8],[52,8],[11,1],[92,15]⟩ ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ ⟨[49,8],[51,8],[50,8],[10,1],[89,15]⟩ ⟨[48,8],[53,8],[49,8],[10,1],[87,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [151,24] [148453,67352,10176,512] [148506,67360,10176,512] [2801,848,64] ⟨[50,8],[50,8],[50,8],[10,1],[90,15]⟩ (u:=[148505,67360,10176,512]) (v:=[148504,67360,10176,512]) rfl rfl rfl rfl rfl
    (hit [151,24] [148505,67360,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ [2855,856,64] rfl rfl rfl)
    (hit [151,24] [148504,67360,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ [2855,856,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [151,24] [148506,67360,10176,512] [148559,67368,10176,512] [2802,848,64] ⟨[50,8],[50,8],[50,8],[10,1],[90,15]⟩ (u:=[148558,67368,10176,512]) (v:=[148557,67368,10176,512]) rfl rfl rfl rfl rfl
    (hit [151,24] [148558,67368,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ [2856,856,64] rfl rfl rfl)
    (hit [151,24] [148557,67368,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ [2856,856,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [151,24] [148559,67368,10176,512] [148612,67376,10176,512] [2803,848,64] ⟨[50,8],[50,8],[50,8],[10,1],[90,15]⟩ (u:=[148611,67376,10176,512]) (v:=[148610,67376,10176,512]) rfl rfl rfl rfl rfl
    (hit [151,24] [148611,67376,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ [2857,856,64] rfl rfl rfl)
    (hit [151,24] [148610,67376,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ [2857,856,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [151,24] [148612,67376,10176,512] [148665,67384,10176,512] [2804,848,64] ⟨[50,8],[50,8],[50,8],[10,1],[90,15]⟩ (u:=[148664,67384,10176,512]) (v:=[148663,67384,10176,512]) rfl rfl rfl rfl rfl
    (hit [151,24] [148664,67384,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ [2858,856,64] rfl rfl rfl)
    (hit [151,24] [148663,67384,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ [2858,856,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [151,24] [148665,67384,10176,512] [148718,67392,10176,512] [2805,848,64] ⟨[50,8],[50,8],[50,8],[10,1],[90,15]⟩ (u:=[148717,67392,10176,512]) (v:=[148716,67392,10176,512]) rfl rfl rfl rfl rfl
    (hit [151,24] [148717,67392,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ [2859,856,64] rfl rfl rfl)
    (hit [151,24] [148716,67392,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ [2859,856,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [151,24] [148718,67392,10176,512] [148771,67400,10176,512] [2806,848,64] ⟨[50,8],[50,8],[50,8],[10,1],[90,15]⟩ (u:=[148770,67400,10176,512]) (v:=[148769,67400,10176,512]) rfl rfl rfl rfl rfl
    (hit [151,24] [148770,67400,10176,512] ⟨[49,8],[51,8],[50,8],[10,1],[89,15]⟩ [2755,840,64] rfl rfl rfl)
    (hit [151,24] [148769,67400,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ [2860,856,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [151,24] [148771,67400,10176,512] [148824,67408,10176,512] [2807,848,64] ⟨[50,8],[50,8],[50,8],[10,1],[90,15]⟩ (u:=[148823,67408,10176,512]) (v:=[148822,67408,10176,512]) rfl rfl rfl rfl rfl
    (tip [151,24] [148823,67408,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ rfl rfl)
    (tip [151,24] [148822,67408,10176,512] ⟨[50,8],[49,8],[51,8],[10,1],[91,15]⟩ rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [151,24] [148824,67408,10176,512] [148877,67416,10176,512] [2808,848,64] ⟨[50,8],[50,8],[50,8],[10,1],[90,15]⟩ (u:=[148876,67416,10176,512]) (v:=[148875,67416,10176,512]) rfl rfl rfl rfl rfl
    (tip [151,24] [148876,67416,10176,512] ⟨[50,8],[50,8],[50,8],[10,1],[90,15]⟩ rfl rfl)
    (tip [151,24] [148875,67416,10176,512] ⟨[50,8],[50,8],[50,8],[10,1],[90,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  exact c9

theorem row152 : Span [152,24] [47118,22536,3600,192] [151686,68264,10240,512] := by
  have h0 := group [152,24] [47118,22536,3600,192] [64220,24960,3100,120] [52,8] ⟨[25,4],[101,16],[25,4],[7,1],[43,7]⟩ ⟨[24,4],[103,16],[24,4],[7,1],[41,7]⟩ ⟨[23,4],[105,16],[23,4],[7,1],[39,7]⟩ ⟨[22,4],[107,16],[22,4],[7,1],[37,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [152,24] [64220,24960,3100,120] [151209,68192,10240,512] [25,4] ⟨[52,8],[47,8],[52,8],[11,1],[93,15]⟩ ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ ⟨[50,8],[51,8],[50,8],[10,1],[90,15]⟩ ⟨[49,8],[53,8],[49,8],[10,1],[88,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [152,24] [151209,68192,10240,512] [151262,68200,10240,512] [2853,856,64] ⟨[50,8],[50,8],[51,8],[10,1],[91,15]⟩ (u:=[151261,68200,10240,512]) (v:=[151260,68200,10240,512]) rfl rfl rfl rfl rfl
    (hit [152,24] [151261,68200,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ [2908,864,64] rfl rfl rfl)
    (hit [152,24] [151260,68200,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ [2908,864,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [152,24] [151262,68200,10240,512] [151315,68208,10240,512] [2854,856,64] ⟨[50,8],[50,8],[51,8],[10,1],[91,15]⟩ (u:=[151314,68208,10240,512]) (v:=[151313,68208,10240,512]) rfl rfl rfl rfl rfl
    (hit [152,24] [151314,68208,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ [2909,864,64] rfl rfl rfl)
    (hit [152,24] [151313,68208,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ [2909,864,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [152,24] [151315,68208,10240,512] [151368,68216,10240,512] [2855,856,64] ⟨[50,8],[50,8],[51,8],[10,1],[91,15]⟩ (u:=[151367,68216,10240,512]) (v:=[151366,68216,10240,512]) rfl rfl rfl rfl rfl
    (hit [152,24] [151367,68216,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ [2910,864,64] rfl rfl rfl)
    (hit [152,24] [151366,68216,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ [2910,864,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [152,24] [151368,68216,10240,512] [151421,68224,10240,512] [2856,856,64] ⟨[50,8],[50,8],[51,8],[10,1],[91,15]⟩ (u:=[151420,68224,10240,512]) (v:=[151419,68224,10240,512]) rfl rfl rfl rfl rfl
    (hit [152,24] [151420,68224,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ [2911,864,64] rfl rfl rfl)
    (hit [152,24] [151419,68224,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ [2911,864,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [152,24] [151421,68224,10240,512] [151474,68232,10240,512] [2857,856,64] ⟨[50,8],[50,8],[51,8],[10,1],[91,15]⟩ (u:=[151473,68232,10240,512]) (v:=[151472,68232,10240,512]) rfl rfl rfl rfl rfl
    (hit [152,24] [151473,68232,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ [2912,864,64] rfl rfl rfl)
    (hit [152,24] [151472,68232,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ [2912,864,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [152,24] [151474,68232,10240,512] [151527,68240,10240,512] [2858,856,64] ⟨[50,8],[50,8],[51,8],[10,1],[91,15]⟩ (u:=[151526,68240,10240,512]) (v:=[151525,68240,10240,512]) rfl rfl rfl rfl rfl
    (hit [152,24] [151526,68240,10240,512] ⟨[50,8],[51,8],[50,8],[10,1],[90,15]⟩ [2806,848,64] rfl rfl rfl)
    (hit [152,24] [151525,68240,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ [2913,864,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [152,24] [151527,68240,10240,512] [151580,68248,10240,512] [2859,856,64] ⟨[50,8],[50,8],[51,8],[10,1],[91,15]⟩ (u:=[151579,68248,10240,512]) (v:=[151578,68248,10240,512]) rfl rfl rfl rfl rfl
    (hit [152,24] [151579,68248,10240,512] ⟨[50,8],[51,8],[50,8],[10,1],[90,15]⟩ [2807,848,64] rfl rfl rfl)
    (hit [152,24] [151578,68248,10240,512] ⟨[50,8],[51,8],[50,8],[10,1],[90,15]⟩ [2807,848,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [152,24] [151580,68248,10240,512] [151633,68256,10240,512] [2860,856,64] ⟨[50,8],[50,8],[51,8],[10,1],[91,15]⟩ (u:=[151632,68256,10240,512]) (v:=[151631,68256,10240,512]) rfl rfl rfl rfl rfl
    (tip [152,24] [151632,68256,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ rfl rfl)
    (tip [152,24] [151631,68256,10240,512] ⟨[51,8],[49,8],[51,8],[11,1],[91,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [152,24] [151633,68256,10240,512] [151686,68264,10240,512] [2861,856,64] ⟨[50,8],[50,8],[51,8],[10,1],[91,15]⟩ (u:=[151685,68264,10240,512]) (v:=[151684,68264,10240,512]) rfl rfl rfl rfl rfl
    (tip [152,24] [151685,68264,10240,512] ⟨[50,8],[50,8],[51,8],[10,1],[91,15]⟩ rfl rfl)
    (tip [152,24] [151684,68264,10240,512] ⟨[50,8],[50,8],[51,8],[10,1],[91,15]⟩ rfl rfl)
  have c10 := overlap c9 h10 rfl
  exact c10

theorem row153 : Span [153,24] [48135,22848,3624,192] [154548,69120,10304,512] := by
  have h0 := group [153,24] [48135,22848,3624,192] [64896,25116,3108,120] [53,8] ⟨[24,4],[103,16],[25,4],[7,1],[42,7]⟩ ⟨[23,4],[105,16],[24,4],[7,1],[40,7]⟩ ⟨[22,4],[107,16],[23,4],[7,1],[38,7]⟩ ⟨[21,4],[109,16],[22,4],[7,1],[36,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [153,24] [64896,25116,3108,120] [153954,69032,10304,512] [25,4] ⟨[52,8],[47,8],[53,8],[11,1],[94,15]⟩ ⟨[51,8],[49,8],[52,8],[11,1],[92,15]⟩ ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ ⟨[49,8],[53,8],[50,8],[10,1],[89,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [153,24] [153954,69032,10304,512] [154008,69040,10304,512] [2851,856,64] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ (u:=[154007,69040,10304,512]) (v:=[154006,69040,10304,512]) rfl rfl rfl rfl rfl
    (hit [153,24] [154007,69040,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2905,864,64] rfl rfl rfl)
    (hit [153,24] [154006,69040,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2905,864,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [153,24] [154008,69040,10304,512] [154062,69048,10304,512] [2852,856,64] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ (u:=[154061,69048,10304,512]) (v:=[154060,69048,10304,512]) rfl rfl rfl rfl rfl
    (hit [153,24] [154061,69048,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2906,864,64] rfl rfl rfl)
    (hit [153,24] [154060,69048,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2906,864,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [153,24] [154062,69048,10304,512] [154116,69056,10304,512] [2853,856,64] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ (u:=[154115,69056,10304,512]) (v:=[154114,69056,10304,512]) rfl rfl rfl rfl rfl
    (hit [153,24] [154115,69056,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2907,864,64] rfl rfl rfl)
    (hit [153,24] [154114,69056,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2907,864,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [153,24] [154116,69056,10304,512] [154170,69064,10304,512] [2854,856,64] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ (u:=[154169,69064,10304,512]) (v:=[154168,69064,10304,512]) rfl rfl rfl rfl rfl
    (hit [153,24] [154169,69064,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2908,864,64] rfl rfl rfl)
    (hit [153,24] [154168,69064,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2908,864,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [153,24] [154170,69064,10304,512] [154224,69072,10304,512] [2855,856,64] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ (u:=[154223,69072,10304,512]) (v:=[154222,69072,10304,512]) rfl rfl rfl rfl rfl
    (hit [153,24] [154223,69072,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2909,864,64] rfl rfl rfl)
    (hit [153,24] [154222,69072,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2909,864,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [153,24] [154224,69072,10304,512] [154278,69080,10304,512] [2856,856,64] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ (u:=[154277,69080,10304,512]) (v:=[154276,69080,10304,512]) rfl rfl rfl rfl rfl
    (hit [153,24] [154277,69080,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2910,864,64] rfl rfl rfl)
    (hit [153,24] [154276,69080,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2910,864,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [153,24] [154278,69080,10304,512] [154332,69088,10304,512] [2857,856,64] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ (u:=[154331,69088,10304,512]) (v:=[154330,69088,10304,512]) rfl rfl rfl rfl rfl
    (hit [153,24] [154331,69088,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2911,864,64] rfl rfl rfl)
    (hit [153,24] [154330,69088,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2911,864,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [153,24] [154332,69088,10304,512] [154386,69096,10304,512] [2858,856,64] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ (u:=[154385,69096,10304,512]) (v:=[154384,69096,10304,512]) rfl rfl rfl rfl rfl
    (hit [153,24] [154385,69096,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2912,864,64] rfl rfl rfl)
    (hit [153,24] [154384,69096,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2912,864,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [153,24] [154386,69096,10304,512] [154440,69104,10304,512] [2859,856,64] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ (u:=[154439,69104,10304,512]) (v:=[154438,69104,10304,512]) rfl rfl rfl rfl rfl
    (hit [153,24] [154439,69104,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2913,864,64] rfl rfl rfl)
    (hit [153,24] [154438,69104,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2913,864,64] rfl rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [153,24] [154440,69104,10304,512] [154494,69112,10304,512] [2860,856,64] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ (u:=[154493,69112,10304,512]) (v:=[154492,69112,10304,512]) rfl rfl rfl rfl rfl
    (tip [153,24] [154493,69112,10304,512] ⟨[50,8],[52,8],[50,8],[10,1],[90,15]⟩ rfl rfl)
    (hit [153,24] [154492,69112,10304,512] ⟨[51,8],[50,8],[51,8],[11,1],[91,15]⟩ [2914,864,64] rfl rfl rfl)
  have c11 := overlap c10 h11 rfl
  have h12 := block [153,24] [154494,69112,10304,512] [154548,69120,10304,512] [2861,856,64] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ (u:=[154547,69120,10304,512]) (v:=[154546,69120,10304,512]) rfl rfl rfl rfl rfl
    (tip [153,24] [154547,69120,10304,512] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ rfl rfl)
    (tip [153,24] [154546,69120,10304,512] ⟨[50,8],[51,8],[51,8],[10,1],[91,15]⟩ rfl rfl)
  have c12 := overlap c11 h12 rfl
  exact c12

theorem row154 : Span [154,24] [49152,23160,3648,192] [157464,69984,10368,512] := by
  have h0 := group [154,24] [49152,23160,3648,192] [66690,25540,3130,120] [53,8] ⟨[25,4],[103,16],[25,4],[7,1],[43,7]⟩ ⟨[24,4],[105,16],[24,4],[7,1],[41,7]⟩ ⟨[23,4],[107,16],[23,4],[7,1],[39,7]⟩ ⟨[22,4],[109,16],[22,4],[7,1],[37,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [154,24] [66690,25540,3130,120] [156816,69888,10368,512] [26,4] ⟨[52,8],[49,8],[52,8],[11,1],[93,15]⟩ ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ ⟨[50,8],[53,8],[50,8],[10,1],[90,15]⟩ ⟨[49,8],[55,8],[49,8],[10,1],[88,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [154,24] [156816,69888,10368,512] [156870,69896,10368,512] [2904,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[156869,69896,10368,512]) (v:=[156868,69896,10368,512]) rfl rfl rfl rfl rfl
    (hit [154,24] [156869,69896,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2959,872,64] rfl rfl rfl)
    (hit [154,24] [156868,69896,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2959,872,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [154,24] [156870,69896,10368,512] [156924,69904,10368,512] [2905,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[156923,69904,10368,512]) (v:=[156922,69904,10368,512]) rfl rfl rfl rfl rfl
    (hit [154,24] [156923,69904,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2960,872,64] rfl rfl rfl)
    (hit [154,24] [156922,69904,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2960,872,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [154,24] [156924,69904,10368,512] [156978,69912,10368,512] [2906,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[156977,69912,10368,512]) (v:=[156976,69912,10368,512]) rfl rfl rfl rfl rfl
    (hit [154,24] [156977,69912,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2961,872,64] rfl rfl rfl)
    (hit [154,24] [156976,69912,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2961,872,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [154,24] [156978,69912,10368,512] [157032,69920,10368,512] [2907,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[157031,69920,10368,512]) (v:=[157030,69920,10368,512]) rfl rfl rfl rfl rfl
    (hit [154,24] [157031,69920,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2962,872,64] rfl rfl rfl)
    (hit [154,24] [157030,69920,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2962,872,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [154,24] [157032,69920,10368,512] [157086,69928,10368,512] [2908,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[157085,69928,10368,512]) (v:=[157084,69928,10368,512]) rfl rfl rfl rfl rfl
    (hit [154,24] [157085,69928,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2963,872,64] rfl rfl rfl)
    (hit [154,24] [157084,69928,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2963,872,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [154,24] [157086,69928,10368,512] [157140,69936,10368,512] [2909,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[157139,69936,10368,512]) (v:=[157138,69936,10368,512]) rfl rfl rfl rfl rfl
    (hit [154,24] [157139,69936,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2964,872,64] rfl rfl rfl)
    (hit [154,24] [157138,69936,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2964,872,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [154,24] [157140,69936,10368,512] [157194,69944,10368,512] [2910,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[157193,69944,10368,512]) (v:=[157192,69944,10368,512]) rfl rfl rfl rfl rfl
    (hit [154,24] [157193,69944,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2965,872,64] rfl rfl rfl)
    (hit [154,24] [157192,69944,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2965,872,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [154,24] [157194,69944,10368,512] [157248,69952,10368,512] [2911,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[157247,69952,10368,512]) (v:=[157246,69952,10368,512]) rfl rfl rfl rfl rfl
    (hit [154,24] [157247,69952,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2966,872,64] rfl rfl rfl)
    (hit [154,24] [157246,69952,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2966,872,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [154,24] [157248,69952,10368,512] [157302,69960,10368,512] [2912,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[157301,69960,10368,512]) (v:=[157300,69960,10368,512]) rfl rfl rfl rfl rfl
    (hit [154,24] [157301,69960,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2967,872,64] rfl rfl rfl)
    (hit [154,24] [157300,69960,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2967,872,64] rfl rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [154,24] [157302,69960,10368,512] [157356,69968,10368,512] [2913,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[157355,69968,10368,512]) (v:=[157354,69968,10368,512]) rfl rfl rfl rfl rfl
    (hit [154,24] [157355,69968,10368,512] ⟨[50,8],[52,8],[51,8],[10,1],[91,15]⟩ [2861,856,64] rfl rfl rfl)
    (hit [154,24] [157354,69968,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ [2968,872,64] rfl rfl rfl)
  have c11 := overlap c10 h11 rfl
  have h12 := block [154,24] [157356,69968,10368,512] [157410,69976,10368,512] [2914,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[157409,69976,10368,512]) (v:=[157408,69976,10368,512]) rfl rfl rfl rfl rfl
    (tip [154,24] [157409,69976,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ rfl rfl)
    (tip [154,24] [157408,69976,10368,512] ⟨[51,8],[50,8],[52,8],[11,1],[92,15]⟩ rfl rfl)
  have c12 := overlap c11 h12 rfl
  have h13 := block [154,24] [157410,69976,10368,512] [157464,69984,10368,512] [2915,864,64] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ (u:=[157463,69984,10368,512]) (v:=[157462,69984,10368,512]) rfl rfl rfl rfl rfl
    (tip [154,24] [157463,69984,10368,512] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ rfl rfl)
    (tip [154,24] [157462,69984,10368,512] ⟨[51,8],[51,8],[51,8],[11,1],[91,15]⟩ rfl rfl)
  have c13 := overlap c12 h13 rfl
  exact c13

theorem row155 : Span [155,24] [50169,23472,3672,192] [160380,70848,10432,512] := by
  have h0 := group [155,24] [50169,23472,3672,192] [67392,25698,3138,120] [53,8] ⟨[25,4],[103,16],[26,4],[8,1],[43,7]⟩ ⟨[24,4],[105,16],[25,4],[7,1],[42,7]⟩ ⟨[23,4],[107,16],[24,4],[7,1],[40,7]⟩ ⟨[22,4],[109,16],[23,4],[7,1],[38,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [155,24] [67392,25698,3138,120] [159840,70768,10432,512] [26,4] ⟨[52,8],[49,8],[53,8],[11,1],[94,15]⟩ ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ ⟨[50,8],[53,8],[51,8],[10,1],[91,15]⟩ ⟨[49,8],[55,8],[50,8],[10,1],[89,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [155,24] [159840,70768,10432,512] [159894,70776,10432,512] [2960,872,64] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ (u:=[159893,70776,10432,512]) (v:=[159892,70776,10432,512]) rfl rfl rfl rfl rfl
    (hit [155,24] [159893,70776,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3016,880,64] rfl rfl rfl)
    (hit [155,24] [159892,70776,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3016,880,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [155,24] [159894,70776,10432,512] [159948,70784,10432,512] [2961,872,64] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ (u:=[159947,70784,10432,512]) (v:=[159946,70784,10432,512]) rfl rfl rfl rfl rfl
    (hit [155,24] [159947,70784,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3017,880,64] rfl rfl rfl)
    (hit [155,24] [159946,70784,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3017,880,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [155,24] [159948,70784,10432,512] [160002,70792,10432,512] [2962,872,64] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ (u:=[160001,70792,10432,512]) (v:=[160000,70792,10432,512]) rfl rfl rfl rfl rfl
    (hit [155,24] [160001,70792,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3018,880,64] rfl rfl rfl)
    (hit [155,24] [160000,70792,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3018,880,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [155,24] [160002,70792,10432,512] [160056,70800,10432,512] [2963,872,64] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ (u:=[160055,70800,10432,512]) (v:=[160054,70800,10432,512]) rfl rfl rfl rfl rfl
    (hit [155,24] [160055,70800,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3019,880,64] rfl rfl rfl)
    (hit [155,24] [160054,70800,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3019,880,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [155,24] [160056,70800,10432,512] [160110,70808,10432,512] [2964,872,64] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ (u:=[160109,70808,10432,512]) (v:=[160108,70808,10432,512]) rfl rfl rfl rfl rfl
    (hit [155,24] [160109,70808,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3020,880,64] rfl rfl rfl)
    (hit [155,24] [160108,70808,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3020,880,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [155,24] [160110,70808,10432,512] [160164,70816,10432,512] [2965,872,64] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ (u:=[160163,70816,10432,512]) (v:=[160162,70816,10432,512]) rfl rfl rfl rfl rfl
    (hit [155,24] [160163,70816,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3021,880,64] rfl rfl rfl)
    (hit [155,24] [160162,70816,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3021,880,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [155,24] [160164,70816,10432,512] [160218,70824,10432,512] [2966,872,64] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ (u:=[160217,70824,10432,512]) (v:=[160216,70824,10432,512]) rfl rfl rfl rfl rfl
    (hit [155,24] [160217,70824,10432,512] ⟨[51,8],[52,8],[51,8],[11,1],[91,15]⟩ [2913,864,64] rfl rfl rfl)
    (hit [155,24] [160216,70824,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ [3022,880,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [155,24] [160218,70824,10432,512] [160272,70832,10432,512] [2967,872,64] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ (u:=[160271,70832,10432,512]) (v:=[160270,70832,10432,512]) rfl rfl rfl rfl rfl
    (hit [155,24] [160271,70832,10432,512] ⟨[51,8],[52,8],[51,8],[11,1],[91,15]⟩ [2914,864,64] rfl rfl rfl)
    (hit [155,24] [160270,70832,10432,512] ⟨[51,8],[52,8],[51,8],[11,1],[91,15]⟩ [2914,864,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [155,24] [160272,70832,10432,512] [160326,70840,10432,512] [2968,872,64] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ (u:=[160325,70840,10432,512]) (v:=[160324,70840,10432,512]) rfl rfl rfl rfl rfl
    (tip [155,24] [160325,70840,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ rfl rfl)
    (tip [155,24] [160324,70840,10432,512] ⟨[52,8],[50,8],[52,8],[11,1],[93,15]⟩ rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [155,24] [160326,70840,10432,512] [160380,70848,10432,512] [2969,872,64] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ (u:=[160379,70848,10432,512]) (v:=[160378,70848,10432,512]) rfl rfl rfl rfl rfl
    (tip [155,24] [160379,70848,10432,512] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ rfl rfl)
    (tip [155,24] [160378,70848,10432,512] ⟨[51,8],[51,8],[52,8],[11,1],[92,15]⟩ rfl rfl)
  have c11 := overlap c10 h11 rfl
  exact c11

theorem row156 : Span [156,24] [49878,23592,3696,192] [163350,71720,10496,512] := by
  have h0 := group [156,24] [49878,23592,3696,192] [69160,26120,3160,120] [54,8] ⟨[25,4],[105,16],[25,4],[7,1],[43,7]⟩ ⟨[24,4],[107,16],[24,4],[7,1],[41,7]⟩ ⟨[23,4],[109,16],[23,4],[7,1],[39,7]⟩ ⟨[22,4],[111,16],[22,4],[7,1],[37,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [156,24] [69160,26120,3160,120] [162910,71656,10496,512] [26,4] ⟨[53,8],[49,8],[53,8],[11,1],[95,15]⟩ ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ ⟨[51,8],[53,8],[51,8],[11,1],[91,15]⟩ ⟨[50,8],[55,8],[50,8],[10,1],[90,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [156,24] [162910,71656,10496,512] [162965,71664,10496,512] [2962,872,64] ⟨[51,8],[52,8],[52,8],[11,1],[92,15]⟩ (u:=[162964,71664,10496,512]) (v:=[162963,71664,10496,512]) rfl rfl rfl rfl rfl
    (hit [156,24] [162964,71664,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3017,880,64] rfl rfl rfl)
    (hit [156,24] [162963,71664,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3017,880,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [156,24] [162965,71664,10496,512] [163020,71672,10496,512] [2963,872,64] ⟨[51,8],[52,8],[52,8],[11,1],[92,15]⟩ (u:=[163019,71672,10496,512]) (v:=[163018,71672,10496,512]) rfl rfl rfl rfl rfl
    (hit [156,24] [163019,71672,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3018,880,64] rfl rfl rfl)
    (hit [156,24] [163018,71672,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3018,880,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [156,24] [163020,71672,10496,512] [163075,71680,10496,512] [2964,872,64] ⟨[51,8],[52,8],[52,8],[11,1],[92,15]⟩ (u:=[163074,71680,10496,512]) (v:=[163073,71680,10496,512]) rfl rfl rfl rfl rfl
    (hit [156,24] [163074,71680,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3019,880,64] rfl rfl rfl)
    (hit [156,24] [163073,71680,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3019,880,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [156,24] [163075,71680,10496,512] [163130,71688,10496,512] [2965,872,64] ⟨[51,8],[52,8],[52,8],[11,1],[92,15]⟩ (u:=[163129,71688,10496,512]) (v:=[163128,71688,10496,512]) rfl rfl rfl rfl rfl
    (hit [156,24] [163129,71688,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3020,880,64] rfl rfl rfl)
    (hit [156,24] [163128,71688,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3020,880,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [156,24] [163130,71688,10496,512] [163185,71696,10496,512] [2966,872,64] ⟨[51,8],[52,8],[52,8],[11,1],[92,15]⟩ (u:=[163184,71696,10496,512]) (v:=[163183,71696,10496,512]) rfl rfl rfl rfl rfl
    (hit [156,24] [163184,71696,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3021,880,64] rfl rfl rfl)
    (hit [156,24] [163183,71696,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3021,880,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [156,24] [163185,71696,10496,512] [163240,71704,10496,512] [2967,872,64] ⟨[51,8],[52,8],[52,8],[11,1],[92,15]⟩ (u:=[163239,71704,10496,512]) (v:=[163238,71704,10496,512]) rfl rfl rfl rfl rfl
    (hit [156,24] [163239,71704,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3022,880,64] rfl rfl rfl)
    (hit [156,24] [163238,71704,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3022,880,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [156,24] [163240,71704,10496,512] [163295,71712,10496,512] [2968,872,64] ⟨[51,8],[52,8],[52,8],[11,1],[92,15]⟩ (u:=[163294,71712,10496,512]) (v:=[163293,71712,10496,512]) rfl rfl rfl rfl rfl
    (tip [156,24] [163294,71712,10496,512] ⟨[51,8],[53,8],[51,8],[11,1],[91,15]⟩ rfl rfl)
    (hit [156,24] [163293,71712,10496,512] ⟨[52,8],[51,8],[52,8],[11,1],[93,15]⟩ [3023,880,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [156,24] [163295,71712,10496,512] [163350,71720,10496,512] [2969,872,64] ⟨[51,8],[52,8],[52,8],[11,1],[92,15]⟩ (u:=[163349,71720,10496,512]) (v:=[163348,71720,10496,512]) rfl rfl rfl rfl rfl
    (tip [156,24] [163349,71720,10496,512] ⟨[51,8],[52,8],[52,8],[11,1],[92,15]⟩ rfl rfl)
    (tip [156,24] [163348,71720,10496,512] ⟨[51,8],[52,8],[52,8],[11,1],[92,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  exact c9

theorem row157 : Span [157,24] [51057,23928,3720,192] [166375,72600,10560,512] := by
  have h0 := group [157,24] [51057,23928,3720,192] [69888,26280,3168,120] [54,8] ⟨[25,4],[105,16],[26,4],[8,1],[43,7]⟩ ⟨[24,4],[107,16],[25,4],[7,1],[42,7]⟩ ⟨[23,4],[109,16],[24,4],[7,1],[40,7]⟩ ⟨[22,4],[111,16],[23,4],[7,1],[38,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [157,24] [69888,26280,3168,120] [165935,72536,10560,512] [26,4] ⟨[53,8],[49,8],[54,8],[11,1],[96,15]⟩ ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ ⟨[51,8],[53,8],[52,8],[11,1],[92,15]⟩ ⟨[50,8],[55,8],[51,8],[10,1],[91,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [157,24] [165935,72536,10560,512] [165990,72544,10560,512] [3017,880,64] ⟨[52,8],[52,8],[52,8],[11,1],[93,15]⟩ (u:=[165989,72544,10560,512]) (v:=[165988,72544,10560,512]) rfl rfl rfl rfl rfl
    (hit [157,24] [165989,72544,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ [3073,888,64] rfl rfl rfl)
    (hit [157,24] [165988,72544,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ [3073,888,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [157,24] [165990,72544,10560,512] [166045,72552,10560,512] [3018,880,64] ⟨[52,8],[52,8],[52,8],[11,1],[93,15]⟩ (u:=[166044,72552,10560,512]) (v:=[166043,72552,10560,512]) rfl rfl rfl rfl rfl
    (hit [157,24] [166044,72552,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ [3074,888,64] rfl rfl rfl)
    (hit [157,24] [166043,72552,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ [3074,888,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [157,24] [166045,72552,10560,512] [166100,72560,10560,512] [3019,880,64] ⟨[52,8],[52,8],[52,8],[11,1],[93,15]⟩ (u:=[166099,72560,10560,512]) (v:=[166098,72560,10560,512]) rfl rfl rfl rfl rfl
    (hit [157,24] [166099,72560,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ [3075,888,64] rfl rfl rfl)
    (hit [157,24] [166098,72560,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ [3075,888,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [157,24] [166100,72560,10560,512] [166155,72568,10560,512] [3020,880,64] ⟨[52,8],[52,8],[52,8],[11,1],[93,15]⟩ (u:=[166154,72568,10560,512]) (v:=[166153,72568,10560,512]) rfl rfl rfl rfl rfl
    (hit [157,24] [166154,72568,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ [3076,888,64] rfl rfl rfl)
    (hit [157,24] [166153,72568,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ [3076,888,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [157,24] [166155,72568,10560,512] [166210,72576,10560,512] [3021,880,64] ⟨[52,8],[52,8],[52,8],[11,1],[93,15]⟩ (u:=[166209,72576,10560,512]) (v:=[166208,72576,10560,512]) rfl rfl rfl rfl rfl
    (hit [157,24] [166209,72576,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ [3077,888,64] rfl rfl rfl)
    (hit [157,24] [166208,72576,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ [3077,888,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [157,24] [166210,72576,10560,512] [166265,72584,10560,512] [3022,880,64] ⟨[52,8],[52,8],[52,8],[11,1],[93,15]⟩ (u:=[166264,72584,10560,512]) (v:=[166263,72584,10560,512]) rfl rfl rfl rfl rfl
    (hit [157,24] [166264,72584,10560,512] ⟨[51,8],[53,8],[52,8],[11,1],[92,15]⟩ [2969,872,64] rfl rfl rfl)
    (hit [157,24] [166263,72584,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ [3078,888,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [157,24] [166265,72584,10560,512] [166320,72592,10560,512] [3023,880,64] ⟨[52,8],[52,8],[52,8],[11,1],[93,15]⟩ (u:=[166319,72592,10560,512]) (v:=[166318,72592,10560,512]) rfl rfl rfl rfl rfl
    (tip [157,24] [166319,72592,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ rfl rfl)
    (tip [157,24] [166318,72592,10560,512] ⟨[52,8],[51,8],[53,8],[11,1],[94,15]⟩ rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [157,24] [166320,72592,10560,512] [166375,72600,10560,512] [3024,880,64] ⟨[52,8],[52,8],[52,8],[11,1],[93,15]⟩ (u:=[166374,72600,10560,512]) (v:=[166373,72600,10560,512]) rfl rfl rfl rfl rfl
    (tip [157,24] [166374,72600,10560,512] ⟨[52,8],[52,8],[52,8],[11,1],[93,15]⟩ rfl rfl)
    (tip [157,24] [166373,72600,10560,512] ⟨[52,8],[52,8],[52,8],[11,1],[93,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  exact c9

theorem row158 : Span [158,24] [52236,24264,3744,192] [169400,73480,10624,512] := by
  have h0 := group [158,24] [52236,24264,3744,192] [71630,26700,3190,120] [54,8] ⟨[26,4],[105,16],[26,4],[8,1],[44,7]⟩ ⟨[25,4],[107,16],[25,4],[7,1],[43,7]⟩ ⟨[24,4],[109,16],[24,4],[7,1],[41,7]⟩ ⟨[23,4],[111,16],[23,4],[7,1],[39,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [158,24] [71630,26700,3190,120] [168905,73408,10624,512] [26,4] ⟨[54,8],[49,8],[54,8],[11,1],[97,15]⟩ ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ ⟨[52,8],[53,8],[52,8],[11,1],[93,15]⟩ ⟨[51,8],[55,8],[51,8],[11,1],[91,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [158,24] [168905,73408,10624,512] [168960,73416,10624,512] [3071,888,64] ⟨[52,8],[52,8],[53,8],[11,1],[94,15]⟩ (u:=[168959,73416,10624,512]) (v:=[168958,73416,10624,512]) rfl rfl rfl rfl rfl
    (hit [158,24] [168959,73416,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ [3128,896,64] rfl rfl rfl)
    (hit [158,24] [168958,73416,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ [3128,896,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [158,24] [168960,73416,10624,512] [169015,73424,10624,512] [3072,888,64] ⟨[52,8],[52,8],[53,8],[11,1],[94,15]⟩ (u:=[169014,73424,10624,512]) (v:=[169013,73424,10624,512]) rfl rfl rfl rfl rfl
    (hit [158,24] [169014,73424,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ [3129,896,64] rfl rfl rfl)
    (hit [158,24] [169013,73424,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ [3129,896,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [158,24] [169015,73424,10624,512] [169070,73432,10624,512] [3073,888,64] ⟨[52,8],[52,8],[53,8],[11,1],[94,15]⟩ (u:=[169069,73432,10624,512]) (v:=[169068,73432,10624,512]) rfl rfl rfl rfl rfl
    (hit [158,24] [169069,73432,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ [3130,896,64] rfl rfl rfl)
    (hit [158,24] [169068,73432,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ [3130,896,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [158,24] [169070,73432,10624,512] [169125,73440,10624,512] [3074,888,64] ⟨[52,8],[52,8],[53,8],[11,1],[94,15]⟩ (u:=[169124,73440,10624,512]) (v:=[169123,73440,10624,512]) rfl rfl rfl rfl rfl
    (hit [158,24] [169124,73440,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ [3131,896,64] rfl rfl rfl)
    (hit [158,24] [169123,73440,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ [3131,896,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [158,24] [169125,73440,10624,512] [169180,73448,10624,512] [3075,888,64] ⟨[52,8],[52,8],[53,8],[11,1],[94,15]⟩ (u:=[169179,73448,10624,512]) (v:=[169178,73448,10624,512]) rfl rfl rfl rfl rfl
    (hit [158,24] [169179,73448,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ [3132,896,64] rfl rfl rfl)
    (hit [158,24] [169178,73448,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ [3132,896,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [158,24] [169180,73448,10624,512] [169235,73456,10624,512] [3076,888,64] ⟨[52,8],[52,8],[53,8],[11,1],[94,15]⟩ (u:=[169234,73456,10624,512]) (v:=[169233,73456,10624,512]) rfl rfl rfl rfl rfl
    (hit [158,24] [169234,73456,10624,512] ⟨[52,8],[53,8],[52,8],[11,1],[93,15]⟩ [3022,880,64] rfl rfl rfl)
    (hit [158,24] [169233,73456,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ [3133,896,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [158,24] [169235,73456,10624,512] [169290,73464,10624,512] [3077,888,64] ⟨[52,8],[52,8],[53,8],[11,1],[94,15]⟩ (u:=[169289,73464,10624,512]) (v:=[169288,73464,10624,512]) rfl rfl rfl rfl rfl
    (hit [158,24] [169289,73464,10624,512] ⟨[52,8],[53,8],[52,8],[11,1],[93,15]⟩ [3023,880,64] rfl rfl rfl)
    (hit [158,24] [169288,73464,10624,512] ⟨[52,8],[53,8],[52,8],[11,1],[93,15]⟩ [3023,880,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [158,24] [169290,73464,10624,512] [169345,73472,10624,512] [3078,888,64] ⟨[52,8],[52,8],[53,8],[11,1],[94,15]⟩ (u:=[169344,73472,10624,512]) (v:=[169343,73472,10624,512]) rfl rfl rfl rfl rfl
    (tip [158,24] [169344,73472,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ rfl rfl)
    (tip [158,24] [169343,73472,10624,512] ⟨[53,8],[51,8],[53,8],[11,1],[95,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [158,24] [169345,73472,10624,512] [169400,73480,10624,512] [3079,888,64] ⟨[52,8],[52,8],[53,8],[11,1],[94,15]⟩ (u:=[169399,73480,10624,512]) (v:=[169398,73480,10624,512]) rfl rfl rfl rfl rfl
    (tip [158,24] [169399,73480,10624,512] ⟨[52,8],[52,8],[53,8],[11,1],[94,15]⟩ rfl rfl)
    (tip [158,24] [169398,73480,10624,512] ⟨[52,8],[52,8],[53,8],[11,1],[94,15]⟩ rfl rfl)
  have c10 := overlap c9 h10 rfl
  exact c10

theorem row159 : Span [159,24] [53415,24600,3768,192] [172480,74368,10688,512] := by
  have h0 := group [159,24] [53415,24600,3768,192] [72384,26862,3198,120] [54,8] ⟨[26,4],[105,16],[27,4],[8,1],[45,7]⟩ ⟨[25,4],[107,16],[26,4],[8,1],[43,7]⟩ ⟨[24,4],[109,16],[25,4],[7,1],[42,7]⟩ ⟨[23,4],[111,16],[24,4],[7,1],[40,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [159,24] [72384,26862,3198,120] [171864,74280,10688,512] [26,4] ⟨[54,8],[49,8],[55,8],[11,1],[98,15]⟩ ⟨[53,8],[51,8],[54,8],[11,1],[96,15]⟩ ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ ⟨[51,8],[55,8],[52,8],[11,1],[92,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [159,24] [171864,74280,10688,512] [171920,74288,10688,512] [3069,888,64] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ (u:=[171919,74288,10688,512]) (v:=[171918,74288,10688,512]) rfl rfl rfl rfl rfl
    (hit [159,24] [171919,74288,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3125,896,64] rfl rfl rfl)
    (hit [159,24] [171918,74288,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3125,896,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [159,24] [171920,74288,10688,512] [171976,74296,10688,512] [3070,888,64] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ (u:=[171975,74296,10688,512]) (v:=[171974,74296,10688,512]) rfl rfl rfl rfl rfl
    (hit [159,24] [171975,74296,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3126,896,64] rfl rfl rfl)
    (hit [159,24] [171974,74296,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3126,896,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [159,24] [171976,74296,10688,512] [172032,74304,10688,512] [3071,888,64] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ (u:=[172031,74304,10688,512]) (v:=[172030,74304,10688,512]) rfl rfl rfl rfl rfl
    (hit [159,24] [172031,74304,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3127,896,64] rfl rfl rfl)
    (hit [159,24] [172030,74304,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3127,896,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [159,24] [172032,74304,10688,512] [172088,74312,10688,512] [3072,888,64] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ (u:=[172087,74312,10688,512]) (v:=[172086,74312,10688,512]) rfl rfl rfl rfl rfl
    (hit [159,24] [172087,74312,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3128,896,64] rfl rfl rfl)
    (hit [159,24] [172086,74312,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3128,896,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [159,24] [172088,74312,10688,512] [172144,74320,10688,512] [3073,888,64] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ (u:=[172143,74320,10688,512]) (v:=[172142,74320,10688,512]) rfl rfl rfl rfl rfl
    (hit [159,24] [172143,74320,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3129,896,64] rfl rfl rfl)
    (hit [159,24] [172142,74320,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3129,896,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [159,24] [172144,74320,10688,512] [172200,74328,10688,512] [3074,888,64] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ (u:=[172199,74328,10688,512]) (v:=[172198,74328,10688,512]) rfl rfl rfl rfl rfl
    (hit [159,24] [172199,74328,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3130,896,64] rfl rfl rfl)
    (hit [159,24] [172198,74328,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3130,896,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [159,24] [172200,74328,10688,512] [172256,74336,10688,512] [3075,888,64] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ (u:=[172255,74336,10688,512]) (v:=[172254,74336,10688,512]) rfl rfl rfl rfl rfl
    (hit [159,24] [172255,74336,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3131,896,64] rfl rfl rfl)
    (hit [159,24] [172254,74336,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3131,896,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [159,24] [172256,74336,10688,512] [172312,74344,10688,512] [3076,888,64] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ (u:=[172311,74344,10688,512]) (v:=[172310,74344,10688,512]) rfl rfl rfl rfl rfl
    (hit [159,24] [172311,74344,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3132,896,64] rfl rfl rfl)
    (hit [159,24] [172310,74344,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3132,896,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [159,24] [172312,74344,10688,512] [172368,74352,10688,512] [3077,888,64] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ (u:=[172367,74352,10688,512]) (v:=[172366,74352,10688,512]) rfl rfl rfl rfl rfl
    (hit [159,24] [172367,74352,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3133,896,64] rfl rfl rfl)
    (hit [159,24] [172366,74352,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3133,896,64] rfl rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [159,24] [172368,74352,10688,512] [172424,74360,10688,512] [3078,888,64] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ (u:=[172423,74360,10688,512]) (v:=[172422,74360,10688,512]) rfl rfl rfl rfl rfl
    (tip [159,24] [172423,74360,10688,512] ⟨[52,8],[54,8],[52,8],[11,1],[93,15]⟩ rfl rfl)
    (hit [159,24] [172422,74360,10688,512] ⟨[53,8],[52,8],[53,8],[11,1],[95,15]⟩ [3134,896,64] rfl rfl rfl)
  have c11 := overlap c10 h11 rfl
  have h12 := block [159,24] [172424,74360,10688,512] [172480,74368,10688,512] [3079,888,64] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ (u:=[172479,74368,10688,512]) (v:=[172478,74368,10688,512]) rfl rfl rfl rfl rfl
    (tip [159,24] [172479,74368,10688,512] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ rfl rfl)
    (tip [159,24] [172478,74368,10688,512] ⟨[52,8],[53,8],[53,8],[11,1],[94,15]⟩ rfl rfl)
  have c12 := overlap c11 h12 rfl
  exact c12

theorem row160 : Span [160,24] [54594,24936,3792,192] [175616,75264,10752,512] := by
  have h0 := group [160,24] [54594,24936,3792,192] [74100,27280,3220,120] [54,8] ⟨[27,4],[105,16],[27,4],[8,1],[46,7]⟩ ⟨[26,4],[107,16],[26,4],[8,1],[44,7]⟩ ⟨[25,4],[109,16],[25,4],[7,1],[43,7]⟩ ⟨[24,4],[111,16],[24,4],[7,1],[41,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [160,24] [74100,27280,3220,120] [174944,75168,10752,512] [27,4] ⟨[54,8],[51,8],[54,8],[11,1],[97,15]⟩ ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ ⟨[52,8],[55,8],[52,8],[11,1],[93,15]⟩ ⟨[51,8],[57,8],[51,8],[11,1],[91,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [160,24] [174944,75168,10752,512] [175000,75176,10752,512] [3124,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[174999,75176,10752,512]) (v:=[174998,75176,10752,512]) rfl rfl rfl rfl rfl
    (hit [160,24] [174999,75176,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3181,904,64] rfl rfl rfl)
    (hit [160,24] [174998,75176,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3181,904,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [160,24] [175000,75176,10752,512] [175056,75184,10752,512] [3125,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[175055,75184,10752,512]) (v:=[175054,75184,10752,512]) rfl rfl rfl rfl rfl
    (hit [160,24] [175055,75184,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3182,904,64] rfl rfl rfl)
    (hit [160,24] [175054,75184,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3182,904,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [160,24] [175056,75184,10752,512] [175112,75192,10752,512] [3126,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[175111,75192,10752,512]) (v:=[175110,75192,10752,512]) rfl rfl rfl rfl rfl
    (hit [160,24] [175111,75192,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3183,904,64] rfl rfl rfl)
    (hit [160,24] [175110,75192,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3183,904,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [160,24] [175112,75192,10752,512] [175168,75200,10752,512] [3127,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[175167,75200,10752,512]) (v:=[175166,75200,10752,512]) rfl rfl rfl rfl rfl
    (hit [160,24] [175167,75200,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3184,904,64] rfl rfl rfl)
    (hit [160,24] [175166,75200,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3184,904,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [160,24] [175168,75200,10752,512] [175224,75208,10752,512] [3128,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[175223,75208,10752,512]) (v:=[175222,75208,10752,512]) rfl rfl rfl rfl rfl
    (hit [160,24] [175223,75208,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3185,904,64] rfl rfl rfl)
    (hit [160,24] [175222,75208,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3185,904,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [160,24] [175224,75208,10752,512] [175280,75216,10752,512] [3129,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[175279,75216,10752,512]) (v:=[175278,75216,10752,512]) rfl rfl rfl rfl rfl
    (hit [160,24] [175279,75216,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3186,904,64] rfl rfl rfl)
    (hit [160,24] [175278,75216,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3186,904,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [160,24] [175280,75216,10752,512] [175336,75224,10752,512] [3130,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[175335,75224,10752,512]) (v:=[175334,75224,10752,512]) rfl rfl rfl rfl rfl
    (hit [160,24] [175335,75224,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3187,904,64] rfl rfl rfl)
    (hit [160,24] [175334,75224,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3187,904,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [160,24] [175336,75224,10752,512] [175392,75232,10752,512] [3131,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[175391,75232,10752,512]) (v:=[175390,75232,10752,512]) rfl rfl rfl rfl rfl
    (hit [160,24] [175391,75232,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3188,904,64] rfl rfl rfl)
    (hit [160,24] [175390,75232,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3188,904,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [160,24] [175392,75232,10752,512] [175448,75240,10752,512] [3132,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[175447,75240,10752,512]) (v:=[175446,75240,10752,512]) rfl rfl rfl rfl rfl
    (hit [160,24] [175447,75240,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3189,904,64] rfl rfl rfl)
    (hit [160,24] [175446,75240,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3189,904,64] rfl rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [160,24] [175448,75240,10752,512] [175504,75248,10752,512] [3133,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[175503,75248,10752,512]) (v:=[175502,75248,10752,512]) rfl rfl rfl rfl rfl
    (hit [160,24] [175503,75248,10752,512] ⟨[52,8],[54,8],[53,8],[11,1],[94,15]⟩ [3079,888,64] rfl rfl rfl)
    (hit [160,24] [175502,75248,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ [3190,904,64] rfl rfl rfl)
  have c11 := overlap c10 h11 rfl
  have h12 := block [160,24] [175504,75248,10752,512] [175560,75256,10752,512] [3134,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[175559,75256,10752,512]) (v:=[175558,75256,10752,512]) rfl rfl rfl rfl rfl
    (tip [160,24] [175559,75256,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ rfl rfl)
    (tip [160,24] [175558,75256,10752,512] ⟨[53,8],[52,8],[54,8],[11,1],[96,15]⟩ rfl rfl)
  have c12 := overlap c11 h12 rfl
  have h13 := block [160,24] [175560,75256,10752,512] [175616,75264,10752,512] [3135,896,64] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ (u:=[175615,75264,10752,512]) (v:=[175614,75264,10752,512]) rfl rfl rfl rfl rfl
    (tip [160,24] [175615,75264,10752,512] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ rfl rfl)
    (tip [160,24] [175614,75264,10752,512] ⟨[53,8],[53,8],[53,8],[11,1],[95,15]⟩ rfl rfl)
  have c13 := overlap c12 h13 rfl
  exact c13

theorem row161 : Span [161,24] [55773,25272,3816,192] [178752,76160,10816,512] := by
  have h0 := group [161,24] [55773,25272,3816,192] [74880,27444,3228,120] [54,8] ⟨[27,4],[105,16],[28,4],[8,1],[47,7]⟩ ⟨[26,4],[107,16],[27,4],[8,1],[45,7]⟩ ⟨[25,4],[109,16],[26,4],[8,1],[43,7]⟩ ⟨[24,4],[111,16],[25,4],[7,1],[42,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [161,24] [74880,27444,3228,120] [178192,76080,10816,512] [27,4] ⟨[54,8],[51,8],[55,8],[11,1],[98,15]⟩ ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ ⟨[52,8],[55,8],[53,8],[11,1],[94,15]⟩ ⟨[51,8],[57,8],[52,8],[11,1],[92,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [161,24] [178192,76080,10816,512] [178248,76088,10816,512] [3182,904,64] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ (u:=[178247,76088,10816,512]) (v:=[178246,76088,10816,512]) rfl rfl rfl rfl rfl
    (hit [161,24] [178247,76088,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3240,912,64] rfl rfl rfl)
    (hit [161,24] [178246,76088,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3240,912,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [161,24] [178248,76088,10816,512] [178304,76096,10816,512] [3183,904,64] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ (u:=[178303,76096,10816,512]) (v:=[178302,76096,10816,512]) rfl rfl rfl rfl rfl
    (hit [161,24] [178303,76096,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3241,912,64] rfl rfl rfl)
    (hit [161,24] [178302,76096,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3241,912,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [161,24] [178304,76096,10816,512] [178360,76104,10816,512] [3184,904,64] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ (u:=[178359,76104,10816,512]) (v:=[178358,76104,10816,512]) rfl rfl rfl rfl rfl
    (hit [161,24] [178359,76104,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3242,912,64] rfl rfl rfl)
    (hit [161,24] [178358,76104,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3242,912,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [161,24] [178360,76104,10816,512] [178416,76112,10816,512] [3185,904,64] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ (u:=[178415,76112,10816,512]) (v:=[178414,76112,10816,512]) rfl rfl rfl rfl rfl
    (hit [161,24] [178415,76112,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3243,912,64] rfl rfl rfl)
    (hit [161,24] [178414,76112,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3243,912,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [161,24] [178416,76112,10816,512] [178472,76120,10816,512] [3186,904,64] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ (u:=[178471,76120,10816,512]) (v:=[178470,76120,10816,512]) rfl rfl rfl rfl rfl
    (hit [161,24] [178471,76120,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3244,912,64] rfl rfl rfl)
    (hit [161,24] [178470,76120,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3244,912,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [161,24] [178472,76120,10816,512] [178528,76128,10816,512] [3187,904,64] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ (u:=[178527,76128,10816,512]) (v:=[178526,76128,10816,512]) rfl rfl rfl rfl rfl
    (hit [161,24] [178527,76128,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3245,912,64] rfl rfl rfl)
    (hit [161,24] [178526,76128,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3245,912,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [161,24] [178528,76128,10816,512] [178584,76136,10816,512] [3188,904,64] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ (u:=[178583,76136,10816,512]) (v:=[178582,76136,10816,512]) rfl rfl rfl rfl rfl
    (hit [161,24] [178583,76136,10816,512] ⟨[53,8],[54,8],[53,8],[11,1],[95,15]⟩ [3133,896,64] rfl rfl rfl)
    (hit [161,24] [178582,76136,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ [3246,912,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [161,24] [178584,76136,10816,512] [178640,76144,10816,512] [3189,904,64] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ (u:=[178639,76144,10816,512]) (v:=[178638,76144,10816,512]) rfl rfl rfl rfl rfl
    (hit [161,24] [178639,76144,10816,512] ⟨[53,8],[54,8],[53,8],[11,1],[95,15]⟩ [3134,896,64] rfl rfl rfl)
    (hit [161,24] [178638,76144,10816,512] ⟨[53,8],[54,8],[53,8],[11,1],[95,15]⟩ [3134,896,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [161,24] [178640,76144,10816,512] [178696,76152,10816,512] [3190,904,64] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ (u:=[178695,76152,10816,512]) (v:=[178694,76152,10816,512]) rfl rfl rfl rfl rfl
    (tip [161,24] [178695,76152,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ rfl rfl)
    (tip [161,24] [178694,76152,10816,512] ⟨[54,8],[52,8],[54,8],[11,1],[97,15]⟩ rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [161,24] [178696,76152,10816,512] [178752,76160,10816,512] [3191,904,64] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ (u:=[178751,76160,10816,512]) (v:=[178750,76160,10816,512]) rfl rfl rfl rfl rfl
    (tip [161,24] [178751,76160,10816,512] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ rfl rfl)
    (tip [161,24] [178750,76160,10816,512] ⟨[53,8],[53,8],[54,8],[11,1],[96,15]⟩ rfl rfl)
  have c11 := overlap c10 h11 rfl
  exact c11

theorem row162 : Span [162,24] [56952,25608,3840,192] [181944,77064,10880,512] := by
  have h0 := group [162,24] [56952,25608,3840,192] [75660,27608,3236,120] [54,8] ⟨[28,4],[105,16],[28,4],[8,1],[48,7]⟩ ⟨[27,4],[107,16],[27,4],[8,1],[46,7]⟩ ⟨[26,4],[109,16],[26,4],[8,1],[44,7]⟩ ⟨[25,4],[111,16],[25,4],[7,1],[43,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [162,24] [75660,27608,3236,120] [181488,77000,10880,512] [27,4] ⟨[55,8],[51,8],[55,8],[11,1],[99,15]⟩ ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ ⟨[53,8],[55,8],[53,8],[11,1],[95,15]⟩ ⟨[52,8],[57,8],[52,8],[11,1],[93,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [162,24] [181488,77000,10880,512] [181545,77008,10880,512] [3184,904,64] ⟨[53,8],[54,8],[54,8],[11,1],[96,15]⟩ (u:=[181544,77008,10880,512]) (v:=[181543,77008,10880,512]) rfl rfl rfl rfl rfl
    (hit [162,24] [181544,77008,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3241,912,64] rfl rfl rfl)
    (hit [162,24] [181543,77008,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3241,912,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [162,24] [181545,77008,10880,512] [181602,77016,10880,512] [3185,904,64] ⟨[53,8],[54,8],[54,8],[11,1],[96,15]⟩ (u:=[181601,77016,10880,512]) (v:=[181600,77016,10880,512]) rfl rfl rfl rfl rfl
    (hit [162,24] [181601,77016,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3242,912,64] rfl rfl rfl)
    (hit [162,24] [181600,77016,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3242,912,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [162,24] [181602,77016,10880,512] [181659,77024,10880,512] [3186,904,64] ⟨[53,8],[54,8],[54,8],[11,1],[96,15]⟩ (u:=[181658,77024,10880,512]) (v:=[181657,77024,10880,512]) rfl rfl rfl rfl rfl
    (hit [162,24] [181658,77024,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3243,912,64] rfl rfl rfl)
    (hit [162,24] [181657,77024,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3243,912,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [162,24] [181659,77024,10880,512] [181716,77032,10880,512] [3187,904,64] ⟨[53,8],[54,8],[54,8],[11,1],[96,15]⟩ (u:=[181715,77032,10880,512]) (v:=[181714,77032,10880,512]) rfl rfl rfl rfl rfl
    (hit [162,24] [181715,77032,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3244,912,64] rfl rfl rfl)
    (hit [162,24] [181714,77032,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3244,912,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [162,24] [181716,77032,10880,512] [181773,77040,10880,512] [3188,904,64] ⟨[53,8],[54,8],[54,8],[11,1],[96,15]⟩ (u:=[181772,77040,10880,512]) (v:=[181771,77040,10880,512]) rfl rfl rfl rfl rfl
    (hit [162,24] [181772,77040,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3245,912,64] rfl rfl rfl)
    (hit [162,24] [181771,77040,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3245,912,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [162,24] [181773,77040,10880,512] [181830,77048,10880,512] [3189,904,64] ⟨[53,8],[54,8],[54,8],[11,1],[96,15]⟩ (u:=[181829,77048,10880,512]) (v:=[181828,77048,10880,512]) rfl rfl rfl rfl rfl
    (hit [162,24] [181829,77048,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3246,912,64] rfl rfl rfl)
    (hit [162,24] [181828,77048,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3246,912,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [162,24] [181830,77048,10880,512] [181887,77056,10880,512] [3190,904,64] ⟨[53,8],[54,8],[54,8],[11,1],[96,15]⟩ (u:=[181886,77056,10880,512]) (v:=[181885,77056,10880,512]) rfl rfl rfl rfl rfl
    (tip [162,24] [181886,77056,10880,512] ⟨[53,8],[55,8],[53,8],[11,1],[95,15]⟩ rfl rfl)
    (hit [162,24] [181885,77056,10880,512] ⟨[54,8],[53,8],[54,8],[11,1],[97,15]⟩ [3247,912,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [162,24] [181887,77056,10880,512] [181944,77064,10880,512] [3191,904,64] ⟨[53,8],[54,8],[54,8],[11,1],[96,15]⟩ (u:=[181943,77064,10880,512]) (v:=[181942,77064,10880,512]) rfl rfl rfl rfl rfl
    (tip [162,24] [181943,77064,10880,512] ⟨[53,8],[54,8],[54,8],[11,1],[96,15]⟩ rfl rfl)
    (tip [162,24] [181942,77064,10880,512] ⟨[53,8],[54,8],[54,8],[11,1],[96,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  exact c9

theorem row163 : Span [163,24] [58131,25944,3864,192] [185193,77976,10944,512] := by
  have h0 := group [163,24] [58131,25944,3864,192] [76440,27772,3244,120] [54,8] ⟨[28,4],[105,16],[29,4],[8,1],[49,7]⟩ ⟨[27,4],[107,16],[28,4],[8,1],[47,7]⟩ ⟨[26,4],[109,16],[27,4],[8,1],[45,7]⟩ ⟨[25,4],[111,16],[26,4],[8,1],[43,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [163,24] [76440,27772,3244,120] [184737,77912,10944,512] [27,4] ⟨[55,8],[51,8],[56,8],[11,1],[100,15]⟩ ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ ⟨[53,8],[55,8],[54,8],[11,1],[96,15]⟩ ⟨[52,8],[57,8],[53,8],[11,1],[94,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [163,24] [184737,77912,10944,512] [184794,77920,10944,512] [3241,912,64] ⟨[54,8],[54,8],[54,8],[11,1],[97,15]⟩ (u:=[184793,77920,10944,512]) (v:=[184792,77920,10944,512]) rfl rfl rfl rfl rfl
    (hit [163,24] [184793,77920,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ [3299,920,64] rfl rfl rfl)
    (hit [163,24] [184792,77920,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ [3299,920,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [163,24] [184794,77920,10944,512] [184851,77928,10944,512] [3242,912,64] ⟨[54,8],[54,8],[54,8],[11,1],[97,15]⟩ (u:=[184850,77928,10944,512]) (v:=[184849,77928,10944,512]) rfl rfl rfl rfl rfl
    (hit [163,24] [184850,77928,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ [3300,920,64] rfl rfl rfl)
    (hit [163,24] [184849,77928,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ [3300,920,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [163,24] [184851,77928,10944,512] [184908,77936,10944,512] [3243,912,64] ⟨[54,8],[54,8],[54,8],[11,1],[97,15]⟩ (u:=[184907,77936,10944,512]) (v:=[184906,77936,10944,512]) rfl rfl rfl rfl rfl
    (hit [163,24] [184907,77936,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ [3301,920,64] rfl rfl rfl)
    (hit [163,24] [184906,77936,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ [3301,920,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [163,24] [184908,77936,10944,512] [184965,77944,10944,512] [3244,912,64] ⟨[54,8],[54,8],[54,8],[11,1],[97,15]⟩ (u:=[184964,77944,10944,512]) (v:=[184963,77944,10944,512]) rfl rfl rfl rfl rfl
    (hit [163,24] [184964,77944,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ [3302,920,64] rfl rfl rfl)
    (hit [163,24] [184963,77944,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ [3302,920,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [163,24] [184965,77944,10944,512] [185022,77952,10944,512] [3245,912,64] ⟨[54,8],[54,8],[54,8],[11,1],[97,15]⟩ (u:=[185021,77952,10944,512]) (v:=[185020,77952,10944,512]) rfl rfl rfl rfl rfl
    (hit [163,24] [185021,77952,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ [3303,920,64] rfl rfl rfl)
    (hit [163,24] [185020,77952,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ [3303,920,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [163,24] [185022,77952,10944,512] [185079,77960,10944,512] [3246,912,64] ⟨[54,8],[54,8],[54,8],[11,1],[97,15]⟩ (u:=[185078,77960,10944,512]) (v:=[185077,77960,10944,512]) rfl rfl rfl rfl rfl
    (hit [163,24] [185078,77960,10944,512] ⟨[53,8],[55,8],[54,8],[11,1],[96,15]⟩ [3191,904,64] rfl rfl rfl)
    (hit [163,24] [185077,77960,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ [3304,920,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [163,24] [185079,77960,10944,512] [185136,77968,10944,512] [3247,912,64] ⟨[54,8],[54,8],[54,8],[11,1],[97,15]⟩ (u:=[185135,77968,10944,512]) (v:=[185134,77968,10944,512]) rfl rfl rfl rfl rfl
    (tip [163,24] [185135,77968,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ rfl rfl)
    (tip [163,24] [185134,77968,10944,512] ⟨[54,8],[53,8],[55,8],[11,1],[98,15]⟩ rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [163,24] [185136,77968,10944,512] [185193,77976,10944,512] [3248,912,64] ⟨[54,8],[54,8],[54,8],[11,1],[97,15]⟩ (u:=[185192,77976,10944,512]) (v:=[185191,77976,10944,512]) rfl rfl rfl rfl rfl
    (tip [163,24] [185192,77976,10944,512] ⟨[54,8],[54,8],[54,8],[11,1],[97,15]⟩ rfl rfl)
    (tip [163,24] [185191,77976,10944,512] ⟨[54,8],[54,8],[54,8],[11,1],[97,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  exact c9

theorem row164 : Span [164,24] [59310,26280,3888,192] [188442,78888,11008,512] := by
  have h0 := group [164,24] [59310,26280,3888,192] [77220,27936,3252,120] [54,8] ⟨[29,4],[105,16],[29,4],[8,1],[50,7]⟩ ⟨[28,4],[107,16],[28,4],[8,1],[48,7]⟩ ⟨[27,4],[109,16],[27,4],[8,1],[46,7]⟩ ⟨[26,4],[111,16],[26,4],[8,1],[44,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [164,24] [77220,27936,3252,120] [187929,78816,11008,512] [27,4] ⟨[56,8],[51,8],[56,8],[11,1],[101,15]⟩ ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ ⟨[54,8],[55,8],[54,8],[11,1],[97,15]⟩ ⟨[53,8],[57,8],[53,8],[11,1],[95,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [164,24] [187929,78816,11008,512] [187986,78824,11008,512] [3297,920,64] ⟨[54,8],[54,8],[55,8],[11,1],[98,15]⟩ (u:=[187985,78824,11008,512]) (v:=[187984,78824,11008,512]) rfl rfl rfl rfl rfl
    (hit [164,24] [187985,78824,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ [3356,928,64] rfl rfl rfl)
    (hit [164,24] [187984,78824,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ [3356,928,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [164,24] [187986,78824,11008,512] [188043,78832,11008,512] [3298,920,64] ⟨[54,8],[54,8],[55,8],[11,1],[98,15]⟩ (u:=[188042,78832,11008,512]) (v:=[188041,78832,11008,512]) rfl rfl rfl rfl rfl
    (hit [164,24] [188042,78832,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ [3357,928,64] rfl rfl rfl)
    (hit [164,24] [188041,78832,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ [3357,928,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [164,24] [188043,78832,11008,512] [188100,78840,11008,512] [3299,920,64] ⟨[54,8],[54,8],[55,8],[11,1],[98,15]⟩ (u:=[188099,78840,11008,512]) (v:=[188098,78840,11008,512]) rfl rfl rfl rfl rfl
    (hit [164,24] [188099,78840,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ [3358,928,64] rfl rfl rfl)
    (hit [164,24] [188098,78840,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ [3358,928,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [164,24] [188100,78840,11008,512] [188157,78848,11008,512] [3300,920,64] ⟨[54,8],[54,8],[55,8],[11,1],[98,15]⟩ (u:=[188156,78848,11008,512]) (v:=[188155,78848,11008,512]) rfl rfl rfl rfl rfl
    (hit [164,24] [188156,78848,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ [3359,928,64] rfl rfl rfl)
    (hit [164,24] [188155,78848,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ [3359,928,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [164,24] [188157,78848,11008,512] [188214,78856,11008,512] [3301,920,64] ⟨[54,8],[54,8],[55,8],[11,1],[98,15]⟩ (u:=[188213,78856,11008,512]) (v:=[188212,78856,11008,512]) rfl rfl rfl rfl rfl
    (hit [164,24] [188213,78856,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ [3360,928,64] rfl rfl rfl)
    (hit [164,24] [188212,78856,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ [3360,928,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [164,24] [188214,78856,11008,512] [188271,78864,11008,512] [3302,920,64] ⟨[54,8],[54,8],[55,8],[11,1],[98,15]⟩ (u:=[188270,78864,11008,512]) (v:=[188269,78864,11008,512]) rfl rfl rfl rfl rfl
    (hit [164,24] [188270,78864,11008,512] ⟨[54,8],[55,8],[54,8],[11,1],[97,15]⟩ [3246,912,64] rfl rfl rfl)
    (hit [164,24] [188269,78864,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ [3361,928,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [164,24] [188271,78864,11008,512] [188328,78872,11008,512] [3303,920,64] ⟨[54,8],[54,8],[55,8],[11,1],[98,15]⟩ (u:=[188327,78872,11008,512]) (v:=[188326,78872,11008,512]) rfl rfl rfl rfl rfl
    (hit [164,24] [188327,78872,11008,512] ⟨[54,8],[55,8],[54,8],[11,1],[97,15]⟩ [3247,912,64] rfl rfl rfl)
    (hit [164,24] [188326,78872,11008,512] ⟨[54,8],[55,8],[54,8],[11,1],[97,15]⟩ [3247,912,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [164,24] [188328,78872,11008,512] [188385,78880,11008,512] [3304,920,64] ⟨[54,8],[54,8],[55,8],[11,1],[98,15]⟩ (u:=[188384,78880,11008,512]) (v:=[188383,78880,11008,512]) rfl rfl rfl rfl rfl
    (tip [164,24] [188384,78880,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ rfl rfl)
    (tip [164,24] [188383,78880,11008,512] ⟨[55,8],[53,8],[55,8],[11,1],[99,15]⟩ rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [164,24] [188385,78880,11008,512] [188442,78888,11008,512] [3305,920,64] ⟨[54,8],[54,8],[55,8],[11,1],[98,15]⟩ (u:=[188441,78888,11008,512]) (v:=[188440,78888,11008,512]) rfl rfl rfl rfl rfl
    (tip [164,24] [188441,78888,11008,512] ⟨[54,8],[54,8],[55,8],[11,1],[98,15]⟩ rfl rfl)
    (tip [164,24] [188440,78888,11008,512] ⟨[54,8],[54,8],[55,8],[11,1],[98,15]⟩ rfl rfl)
  have c10 := overlap c9 h10 rfl
  exact c10

theorem row165 : Span [165,24] [60489,26616,3912,192] [191748,79808,11072,512] := by
  have h0 := group [165,24] [60489,26616,3912,192] [78000,28100,3260,120] [53,8] ⟨[30,4],[103,16],[31,4],[8,1],[53,7]⟩ ⟨[29,4],[105,16],[30,4],[8,1],[51,7]⟩ ⟨[28,4],[107,16],[29,4],[8,1],[49,7]⟩ ⟨[27,4],[109,16],[28,4],[8,1],[47,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [165,24] [78000,28100,3260,120] [191110,79720,11072,512] [27,4] ⟨[56,8],[51,8],[57,8],[11,1],[102,15]⟩ ⟨[55,8],[53,8],[56,8],[11,1],[100,15]⟩ ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ ⟨[53,8],[57,8],[54,8],[11,1],[96,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [165,24] [191110,79720,11072,512] [191168,79728,11072,512] [3295,920,64] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ (u:=[191167,79728,11072,512]) (v:=[191166,79728,11072,512]) rfl rfl rfl rfl rfl
    (hit [165,24] [191167,79728,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3353,928,64] rfl rfl rfl)
    (hit [165,24] [191166,79728,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3353,928,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [165,24] [191168,79728,11072,512] [191226,79736,11072,512] [3296,920,64] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ (u:=[191225,79736,11072,512]) (v:=[191224,79736,11072,512]) rfl rfl rfl rfl rfl
    (hit [165,24] [191225,79736,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3354,928,64] rfl rfl rfl)
    (hit [165,24] [191224,79736,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3354,928,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [165,24] [191226,79736,11072,512] [191284,79744,11072,512] [3297,920,64] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ (u:=[191283,79744,11072,512]) (v:=[191282,79744,11072,512]) rfl rfl rfl rfl rfl
    (hit [165,24] [191283,79744,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3355,928,64] rfl rfl rfl)
    (hit [165,24] [191282,79744,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3355,928,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [165,24] [191284,79744,11072,512] [191342,79752,11072,512] [3298,920,64] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ (u:=[191341,79752,11072,512]) (v:=[191340,79752,11072,512]) rfl rfl rfl rfl rfl
    (hit [165,24] [191341,79752,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3356,928,64] rfl rfl rfl)
    (hit [165,24] [191340,79752,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3356,928,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [165,24] [191342,79752,11072,512] [191400,79760,11072,512] [3299,920,64] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ (u:=[191399,79760,11072,512]) (v:=[191398,79760,11072,512]) rfl rfl rfl rfl rfl
    (hit [165,24] [191399,79760,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3357,928,64] rfl rfl rfl)
    (hit [165,24] [191398,79760,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3357,928,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [165,24] [191400,79760,11072,512] [191458,79768,11072,512] [3300,920,64] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ (u:=[191457,79768,11072,512]) (v:=[191456,79768,11072,512]) rfl rfl rfl rfl rfl
    (hit [165,24] [191457,79768,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3358,928,64] rfl rfl rfl)
    (hit [165,24] [191456,79768,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3358,928,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [165,24] [191458,79768,11072,512] [191516,79776,11072,512] [3301,920,64] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ (u:=[191515,79776,11072,512]) (v:=[191514,79776,11072,512]) rfl rfl rfl rfl rfl
    (hit [165,24] [191515,79776,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3359,928,64] rfl rfl rfl)
    (hit [165,24] [191514,79776,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3359,928,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [165,24] [191516,79776,11072,512] [191574,79784,11072,512] [3302,920,64] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ (u:=[191573,79784,11072,512]) (v:=[191572,79784,11072,512]) rfl rfl rfl rfl rfl
    (hit [165,24] [191573,79784,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3360,928,64] rfl rfl rfl)
    (hit [165,24] [191572,79784,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3360,928,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [165,24] [191574,79784,11072,512] [191632,79792,11072,512] [3303,920,64] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ (u:=[191631,79792,11072,512]) (v:=[191630,79792,11072,512]) rfl rfl rfl rfl rfl
    (hit [165,24] [191631,79792,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3361,928,64] rfl rfl rfl)
    (hit [165,24] [191630,79792,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3361,928,64] rfl rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [165,24] [191632,79792,11072,512] [191690,79800,11072,512] [3304,920,64] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ (u:=[191689,79800,11072,512]) (v:=[191688,79800,11072,512]) rfl rfl rfl rfl rfl
    (tip [165,24] [191689,79800,11072,512] ⟨[54,8],[56,8],[54,8],[11,1],[97,15]⟩ rfl rfl)
    (hit [165,24] [191688,79800,11072,512] ⟨[55,8],[54,8],[55,8],[11,1],[99,15]⟩ [3362,928,64] rfl rfl rfl)
  have c11 := overlap c10 h11 rfl
  have h12 := block [165,24] [191690,79800,11072,512] [191748,79808,11072,512] [3305,920,64] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ (u:=[191747,79808,11072,512]) (v:=[191746,79808,11072,512]) rfl rfl rfl rfl rfl
    (tip [165,24] [191747,79808,11072,512] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ rfl rfl)
    (tip [165,24] [191746,79808,11072,512] ⟨[54,8],[55,8],[55,8],[11,1],[98,15]⟩ rfl rfl)
  have c12 := overlap c11 h12 rfl
  exact c12

theorem row166 : Span [166,24] [61668,26952,3936,192] [195112,80736,11136,512] := by
  have h0 := group [166,24] [61668,26952,3936,192] [79794,28524,3282,120] [53,8] ⟨[31,4],[103,16],[31,4],[8,1],[54,7]⟩ ⟨[30,4],[105,16],[30,4],[8,1],[52,7]⟩ ⟨[29,4],[107,16],[29,4],[8,1],[50,7]⟩ ⟨[28,4],[109,16],[28,4],[8,1],[48,7]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h1 := group [166,24] [79794,28524,3282,120] [194416,80640,11136,512] [28,4] ⟨[56,8],[53,8],[56,8],[11,1],[101,15]⟩ ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ ⟨[54,8],[57,8],[54,8],[11,1],[97,15]⟩ ⟨[53,8],[59,8],[53,8],[11,1],[95,15]⟩ rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have c1 := overlap h0 h1 rfl
  have h2 := block [166,24] [194416,80640,11136,512] [194474,80648,11136,512] [3352,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[194473,80648,11136,512]) (v:=[194472,80648,11136,512]) rfl rfl rfl rfl rfl
    (hit [166,24] [194473,80648,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3411,936,64] rfl rfl rfl)
    (hit [166,24] [194472,80648,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3411,936,64] rfl rfl rfl)
  have c2 := overlap c1 h2 rfl
  have h3 := block [166,24] [194474,80648,11136,512] [194532,80656,11136,512] [3353,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[194531,80656,11136,512]) (v:=[194530,80656,11136,512]) rfl rfl rfl rfl rfl
    (hit [166,24] [194531,80656,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3412,936,64] rfl rfl rfl)
    (hit [166,24] [194530,80656,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3412,936,64] rfl rfl rfl)
  have c3 := overlap c2 h3 rfl
  have h4 := block [166,24] [194532,80656,11136,512] [194590,80664,11136,512] [3354,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[194589,80664,11136,512]) (v:=[194588,80664,11136,512]) rfl rfl rfl rfl rfl
    (hit [166,24] [194589,80664,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3413,936,64] rfl rfl rfl)
    (hit [166,24] [194588,80664,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3413,936,64] rfl rfl rfl)
  have c4 := overlap c3 h4 rfl
  have h5 := block [166,24] [194590,80664,11136,512] [194648,80672,11136,512] [3355,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[194647,80672,11136,512]) (v:=[194646,80672,11136,512]) rfl rfl rfl rfl rfl
    (hit [166,24] [194647,80672,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3414,936,64] rfl rfl rfl)
    (hit [166,24] [194646,80672,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3414,936,64] rfl rfl rfl)
  have c5 := overlap c4 h5 rfl
  have h6 := block [166,24] [194648,80672,11136,512] [194706,80680,11136,512] [3356,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[194705,80680,11136,512]) (v:=[194704,80680,11136,512]) rfl rfl rfl rfl rfl
    (hit [166,24] [194705,80680,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3415,936,64] rfl rfl rfl)
    (hit [166,24] [194704,80680,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3415,936,64] rfl rfl rfl)
  have c6 := overlap c5 h6 rfl
  have h7 := block [166,24] [194706,80680,11136,512] [194764,80688,11136,512] [3357,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[194763,80688,11136,512]) (v:=[194762,80688,11136,512]) rfl rfl rfl rfl rfl
    (hit [166,24] [194763,80688,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3416,936,64] rfl rfl rfl)
    (hit [166,24] [194762,80688,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3416,936,64] rfl rfl rfl)
  have c7 := overlap c6 h7 rfl
  have h8 := block [166,24] [194764,80688,11136,512] [194822,80696,11136,512] [3358,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[194821,80696,11136,512]) (v:=[194820,80696,11136,512]) rfl rfl rfl rfl rfl
    (hit [166,24] [194821,80696,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3417,936,64] rfl rfl rfl)
    (hit [166,24] [194820,80696,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3417,936,64] rfl rfl rfl)
  have c8 := overlap c7 h8 rfl
  have h9 := block [166,24] [194822,80696,11136,512] [194880,80704,11136,512] [3359,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[194879,80704,11136,512]) (v:=[194878,80704,11136,512]) rfl rfl rfl rfl rfl
    (hit [166,24] [194879,80704,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3418,936,64] rfl rfl rfl)
    (hit [166,24] [194878,80704,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3418,936,64] rfl rfl rfl)
  have c9 := overlap c8 h9 rfl
  have h10 := block [166,24] [194880,80704,11136,512] [194938,80712,11136,512] [3360,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[194937,80712,11136,512]) (v:=[194936,80712,11136,512]) rfl rfl rfl rfl rfl
    (hit [166,24] [194937,80712,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3419,936,64] rfl rfl rfl)
    (hit [166,24] [194936,80712,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3419,936,64] rfl rfl rfl)
  have c10 := overlap c9 h10 rfl
  have h11 := block [166,24] [194938,80712,11136,512] [194996,80720,11136,512] [3361,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[194995,80720,11136,512]) (v:=[194994,80720,11136,512]) rfl rfl rfl rfl rfl
    (hit [166,24] [194995,80720,11136,512] ⟨[54,8],[56,8],[55,8],[11,1],[98,15]⟩ [3305,920,64] rfl rfl rfl)
    (hit [166,24] [194994,80720,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ [3420,936,64] rfl rfl rfl)
  have c11 := overlap c10 h11 rfl
  have h12 := block [166,24] [194996,80720,11136,512] [195054,80728,11136,512] [3362,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[195053,80728,11136,512]) (v:=[195052,80728,11136,512]) rfl rfl rfl rfl rfl
    (tip [166,24] [195053,80728,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ rfl rfl)
    (tip [166,24] [195052,80728,11136,512] ⟨[55,8],[54,8],[56,8],[11,1],[100,15]⟩ rfl rfl)
  have c12 := overlap c11 h12 rfl
  have h13 := block [166,24] [195054,80728,11136,512] [195112,80736,11136,512] [3363,928,64] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ (u:=[195111,80736,11136,512]) (v:=[195110,80736,11136,512]) rfl rfl rfl rfl rfl
    (tip [166,24] [195111,80736,11136,512] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ rfl rfl)
    (tip [166,24] [195110,80736,11136,512] ⟨[55,8],[55,8],[55,8],[11,1],[99,15]⟩ rfl rfl)
  have c13 := overlap c12 h13 rfl
  exact c13

/-! ## Assembly -/

def Floor (n b q : Nat) := b*q ≤ n ∧ n < b*(q+1)

theorem uniqueFloor {n b i j : Nat} (x : Floor n b i) (y : Floor n b j) : i = j :=
  Nat.le_antisymm
    (Nat.le_of_not_lt fun e => Nat.not_lt_of_ge
      (Nat.le_trans (Nat.mul_le_mul_left b e) x.1) y.2)
    (Nat.le_of_not_lt fun e => Nat.not_lt_of_ge
      (Nat.le_trans (Nat.mul_le_mul_left b e) y.1) x.2)

def Window (n l h : Nat) :=
  ∃ e u a b c, Floor n 12 e ∧ n = 8*e+10+u ∧
    l = 6*(e+1)*(e+1)*u+3*n+18 ∧
    Floor (n+8) 3 a ∧ Floor (n+9) 3 b ∧ Floor (n+10) 3 c ∧ h = a*b*c

def Full (n : Nat) := ∃ l h, Window n l h ∧ l ≤ h ∧ Covers n l h

theorem exactRange {n l h : Nat} (f : Full n) (w : Window n l h) : Covers n l h := by
  obtain ⟨L,H,⟨e,u,a,b,c,E,U,r,A,B,C,s⟩,_,cov⟩ := f
  obtain ⟨i,v,x,y,z,I,V,t,X,Y,Z,g⟩ := w
  cases uniqueFloor E I
  cases uniqueFloor A X
  cases uniqueFloor B Y
  cases uniqueFloor C Z
  cases equal (U.symm.trans V)
  rw [t, g, ← r, ← s]
  exact cov

def floorP (n b q : P) :=
  (b *: q ≤: n) && (n +: [1] ≤: b *: (q +: [1]))

theorem floorCert (t : Nat) {n b q : P} (f : floorP n b q = true) :
    Floor (val t n) (val t b) (val t q) := by
  have l := vl t (unpack f).1
  have h := vl t (unpack f).2
  rw [vm] at l
  rw [vp,vm,vp] at h
  exact ⟨l,h⟩

theorem fullRow {n l h : P} (e u a b c : P) (f : Span n l h) (ordered : (l ≤: h) = true)
    (E : floorP n [12] e = true) (U : sameP n ([8] *: e +: [10] +: u) = true)
    (L : sameP l ([6] *: (e +: [1]) *: (e +: [1]) *: u +: [3] *: n +: [18]) = true)
    (A : floorP (n +: [8]) [3] a = true) (B : floorP (n +: [9]) [3] b = true)
    (C : floorP (n +: [10]) [3] c = true) (H : sameP h (a *: b *: c) = true) :
    ∀ t, Full (val t n) := by
  intro t
  have eq := ve t U
  have lo := ve t L
  have hi := ve t H
  have x := floorCert t A
  have y := floorCert t B
  have z := floorCert t C
  rw [vp,vp,vm] at eq
  rw [vp,vp,vm,vm,vm,vm,vp] at lo
  rw [vm,vm] at hi
  rw [vp] at x y z
  exact ⟨_,_,⟨_,_,_,_,_,floorCert t E,eq,lo,x,y,z,hi⟩,vl t ordered,f t⟩

theorem byResidue (k r : Nat) (h : r < 24) : Full (143+r+24*k) := by
  rw [Nat.mul_comm 24]
  cases r
  ·
    exact fullRow [11,2] [45,8] [50,8] [50,8] [51,8] row143 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [38,8] [50,8] [51,8] [51,8] row144 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [39,8] [51,8] [51,8] [51,8] row145 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [40,8] [51,8] [51,8] [52,8] row146 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [41,8] [51,8] [52,8] [52,8] row147 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [42,8] [52,8] [52,8] [52,8] row148 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [43,8] [52,8] [52,8] [53,8] row149 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [44,8] [52,8] [53,8] [53,8] row150 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [45,8] [53,8] [53,8] [53,8] row151 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [46,8] [53,8] [53,8] [54,8] row152 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [47,8] [53,8] [54,8] [54,8] row153 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [48,8] [54,8] [54,8] [54,8] row154 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [12,2] [49,8] [54,8] [54,8] [55,8] row155 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [42,8] [54,8] [55,8] [55,8] row156 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [43,8] [55,8] [55,8] [55,8] row157 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [44,8] [55,8] [55,8] [56,8] row158 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [45,8] [55,8] [56,8] [56,8] row159 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [46,8] [56,8] [56,8] [56,8] row160 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [47,8] [56,8] [56,8] [57,8] row161 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [48,8] [56,8] [57,8] [57,8] row162 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [49,8] [57,8] [57,8] [57,8] row163 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [50,8] [57,8] [57,8] [58,8] row164 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [51,8] [57,8] [58,8] [58,8] row165 rfl rfl rfl rfl rfl rfl rfl rfl k
  rename_i r
  cases r
  ·
    exact fullRow [13,2] [52,8] [58,8] [58,8] [58,8] row166 rfl rfl rfl rfl rfl rfl rfl rfl k
  ·
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 24 _) h)

theorem upper_cover {n : Nat} (h : 143 ≤ n) : Full n := by
  obtain ⟨m,rfl⟩ := Nat.le.dest h
  obtain ⟨k,r,e,b⟩ := divide m 24 (by decide)
  rw [e,Nat.add_comm (24*k),← Nat.add_assoc]
  exact byResidue k r b

theorem finite_cover {n l h : Nat} (size : 143 ≤ n ∧ n ≤ 511) (w : Window n l h) :
    Covers n l h := exactRange (upper_cover size.1) w

theorem asymptotic_cover {n l h : Nat} (size : 512 ≤ n) (w : Window n l h) :
    Covers n l h := exactRange (upper_cover (Nat.le_trans (by decide : 143 ≤ 512) size)) w

theorem nonempty {n : Nat} (hn : 143 ≤ n) :
    ∃ l h, Window n l h ∧ HasParameters n l ∧ HasParameters n h := by
  obtain ⟨l,h,w,o,f⟩ := upper_cover hn
  exact ⟨l,h,w,f l (Nat.le_refl _) o,f h o (Nat.le_refl _)⟩

-- Balanced arms, with b the largest. The extra three in b+3 turn
-- floor((n+1)/3) into the width of the top interval.
theorem balanced_top {n : Nat} (hn : 9 ≤ n) :
    ∃ a b c, 2 ≤ a ∧ a ≤ c ∧ c ≤ b ∧ b ≤ a+1 ∧ a+b+c+1 = n ∧
      Floor (n+1) 3 b ∧ ∀ d, d ≤ b+3 → Gap a b c d := by
  obtain ⟨m,rfl⟩ := Nat.le.dest hn
  obtain ⟨q,r,e,h⟩ := divide m 3 (by decide)
  rw [e]
  have make (a b c : Nat) (x : 2 ≤ a) (y : a ≤ c) (z : c ≤ b) (u : b ≤ a+1)
      (v : a+b+c+1 = 9+(3*q+r)) (f : Floor (9+(3*q+r)+1) 3 b) :
      2 ≤ a ∧ a ≤ c ∧ c ≤ b ∧ b ≤ a+1 ∧ a+b+c+1 = 9+(3*q+r) ∧
      Floor (9+(3*q+r)+1) 3 b ∧ ∀ d, d ≤ b+3 → Gap a b c d := by
    have l : 9 ≤ a+b+c+1 := by rw [v]; exact Nat.le_add_right _ _
    exact ⟨x,y,z,u,v,f,fun _ => top_interval x y z u (Nat.le_of_lt_succ l)⟩
  have tripleQ : 3*q = q+q+q := by rw [Nat.succ_mul 2,Nat.succ_mul 1,Nat.one_mul]
  have sz : 2 ≤ q+2 := Nat.le_add_left _ _
  have sz' := Nat.le_trans sz (Nat.le_succ _)
  match r with
  | 0 =>
    refine ⟨_,_,_,make (q+2) (q+3) (q+3) sz (Nat.le_succ _) (Nat.le_refl _)
      (Nat.le_refl _) ?_ ?_⟩
    · rw [tripleQ]
      change q+2+(q+3)+(q+3)+1 = (2+3+3+1)+(q+q+q)
      poly
    · unfold Floor
      rw [Nat.mul_add, Nat.mul_add, Nat.add_comm 9]
      exact ⟨Nat.add_le_add_left (by decide : 9 ≤ 10) _,Nat.add_lt_add_left (by decide : 10 < 12) _⟩
  | 1 =>
    refine ⟨_,_,_,make (q+3) (q+3) (q+3) sz' (Nat.le_refl _) (Nat.le_refl _)
      (Nat.le_succ _) ?_ ?_⟩
    · rw [tripleQ]
      change q+3+(q+3)+(q+3)+1 = (3+3+3)+(q+q+q+1)
      poly
    · unfold Floor
      rw [Nat.mul_add, Nat.mul_add, Nat.add_comm 9,Nat.add_assoc]
      exact ⟨Nat.add_le_add_left (by decide : 9 ≤ 11) _,Nat.add_lt_add_left (by decide : 11 < 12) _⟩
  | 2 =>
    refine ⟨_,_,_,make (q+3) (q+4) (q+3) sz' (Nat.le_refl _) (Nat.le_succ _)
      (Nat.le_refl _) ?_ ?_⟩
    · rw [tripleQ]
      change q+3+(q+(3+1))+(q+3)+1 = (3+3+3)+(q+q+q+(1+1))
      poly
    · unfold Floor
      rw [Nat.mul_add, Nat.mul_add, Nat.add_comm 9,Nat.add_assoc]
      exact ⟨Nat.le_refl _,Nat.add_lt_add_left (by decide : 12 < 15) _⟩
  | t+3 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 t) h)

end UpperSpectrum.FiniteCover
