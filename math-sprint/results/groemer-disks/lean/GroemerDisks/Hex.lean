module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace GroemerDisks
set_option maxHeartbeats 2500000

/-! The discrete twice-area of a positively oriented triangular face is 1.
A path records its axial displacement and the determinant sum along its steps. -/

def form (x y z : ℤ) := x^2+3*y^2+3*z^2

private theorem sq3 (x : ℤ) :
    (x^2 % 3 = 0 ∧ x%3 = 0) ∨ x^2%3 = 1 := by
  rw [sq, Int.mul_emod]
  have h : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases h with h|h|h <;> rw [h] <;> decide

/-- The only descent needed for the exceptional obstruction. -/
theorem form_descent {x y z m : ℤ} (h : form x y z = 9*m) :
    form (x/3) (y/3) (z/3) = m := by
  unfold form at *
  have hx : x = 3*(x/3) := by rcases sq3 x with h|h <;> omega
  have hs : 3*(x/3)^2 + y^2 + z^2 = 3*m := by
    rw [hx] at h
    linarith
  have hh : y = 3*(y/3) ∧ z = 3*(z/3) := by
    rcases sq3 y with hy|hy <;> rcases sq3 z with hz|hz <;> omega
  rw [hh.1,hh.2] at hs
  linarith

theorem no_form (x y z m : ℤ) (j : ℕ) : form x y z ≠ 9^j*(3*m+2) := by
  induction j generalizing x y z with
  | zero =>
    simp only [pow_zero,one_mul,form]
    rcases sq3 x with h|h <;> omega
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact fun h => ih _ _ _ (form_descent h)

structure Walk where
  x : ℤ
  y : ℤ
  t : ℤ
  deriving DecidableEq

def merge (u v : Walk) : Walk :=
  ⟨u.x+v.x,u.y+v.y,u.t+v.t+u.x*v.y-u.y*v.x⟩

theorem merge_assoc (u v w : Walk) :
    merge (merge u v) w = merge u (merge v w) := by
  simp only [merge, Walk.mk.injEq]
  constructor
  · ring
  constructor <;> ring

def loop (n : ℤ) : Walk := ⟨0,0,n⟩

def dir (i : ℤ) : Walk :=
   match i%6 with
   | 0 => ⟨1,0,0⟩
   | 1 => ⟨0,1,0⟩
   | 2 => ⟨-1,1,0⟩
   | 3 => ⟨-1,0,0⟩
   | 4 => ⟨0,-1,0⟩
   | _ => ⟨1,-1,0⟩

theorem dir_congr {i j : ℤ} (h : i%6=j%6) : dir i=dir j := by
  unfold dir
  rw [h]

theorem dir_corners (i : ℤ) :
    merge (dir i) (dir (i+3)) = loop 0 ∧
    merge (dir i) (merge (dir (i+2)) (dir (i+4))) = loop 1 := by
  have h : i%6=0 ∨ i%6=1 ∨ i%6=2 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 := by omega
  rcases h with h|h|h|h|h|h <;>
    rw [dir_congr (show i%6=(i%6)%6 by omega),
        dir_congr (show (i+2)%6=(i%6+2)%6 by omega),
        dir_congr (show (i+3)%6=(i%6+3)%6 by omega),
        dir_congr (show (i+4)%6=(i%6+4)%6 by omega), h] <;> decide

def trace : List ℤ → Walk
  | [] => loop 0
  | a::l => merge (dir a) (trace l)

theorem trace_append (u v : List ℤ) :
    trace (u++v)=merge (trace u) (trace v) := by
  induction u with
  | nil => simp [trace,loop,merge]
  | cons a l ih => simp only [List.cons_append,trace,ih,merge_assoc]

def ray (v : Walk) (n : ℤ) : Walk := ⟨n*v.x,n*v.y,0⟩

theorem trace_run (i : ℤ) (n : ℕ) :
    trace (List.replicate n i) = ray (dir i) n := by
  have h0 : (dir i).t = 0 := by unfold dir; split <;> rfl
  induction n with
  | zero => simp [trace,loop,ray]
  | succ n ih =>
    simp only [List.replicate_succ,trace,ih,ray,merge,Walk.mk.injEq,h0,
      Nat.cast_succ]
    constructor
    · ring
    constructor <;> ring

theorem loop_rotate {v w : Walk} {n : ℤ} (h : merge v w = loop n) :
    merge w v = loop n := by
  simp only [merge,loop,Walk.mk.injEq] at *
  obtain ⟨hx,hy,ht⟩ := h
  exact ⟨by omega,by omega,by
    rw [show w.x= -v.x by omega,show w.y= -v.y by omega] at ht ⊢; linarith⟩

/-- The determinant identity for any six consecutive blocks. Empty
directions and vanishing sides are allowed. -/
theorem hex_identity (a b c d e f T : ℤ)
    (h : merge (ray (dir 0) a) (merge (ray (dir 1) b) (merge (ray (dir 2) c)
      (merge (ray (dir 3) d) (merge (ray (dir 4) e) (ray (dir 5) f))))) = loop T) :
    (a+b+c+d+e+f)^2 - 6*T = form (a+c-2*e) (a-c) (a-d) := by
  have hd0 : dir 0 = ⟨1,0,0⟩ := rfl
  have hd1 : dir 1 = ⟨0,1,0⟩ := rfl
  have hd2 : dir 2 = ⟨-1,1,0⟩ := rfl
  have hd3 : dir 3 = ⟨-1,0,0⟩ := rfl
  have hd4 : dir 4 = ⟨0,-1,0⟩ := rfl
  have hd5 : dir 5 = ⟨1,-1,0⟩ := rfl
  simp only [hd0,hd1,hd2,hd3,hd4,hd5,merge,ray,loop,Walk.mk.injEq] at h
  obtain ⟨hx,hy,ht⟩ := h
  rw [← ht,show e=b+a-d by linarith,show f=c-a+d by linarith,form]
  ring

private theorem strip (u : List ℤ) (k : ℤ)
    (hs : u.Pairwise (· ≤ ·)) (hb : ∀ i ∈ u, k ≤ i ∧ i ≤ 6) :
    ∃ n v, u = List.replicate n k ++ v ∧ v.Pairwise (· ≤ ·) ∧
      (∀ i ∈ v, k+1 ≤ i ∧ i ≤ 6) := by
  induction u with
  | nil => exact ⟨0,[],rfl,hs,by simp⟩
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.pairwise_cons.mp hs
    by_cases h : a=k
    · obtain ⟨n,v,he,hv,hc⟩ := ih hu (fun i hi => hb i (by simp [hi]))
      exact ⟨n+1,v,by simp [List.replicate_succ,h,he],hv,hc⟩
    refine ⟨0,a::u,rfl,hs,?_⟩
    intro i hi
    have h1 := hb i hi
    have h2 := hb a (by simp)
    rcases List.mem_cons.mp hi with rfl|hm
    · omega
    have := ha i hm
    omega

theorem trace_form {u : List ℤ} (hs : u.Pairwise (· ≤ ·))
    (hb : ∀ i ∈ u, 0 ≤ i ∧ i ≤ 6) {T : ℤ} (ht : trace u = loop T) :
    ∃ x y z : ℤ, (u.length : ℤ)^2-6*T = form x y z := by
  obtain ⟨a,v,rfl,h1,h2⟩ := strip u 0 hs hb
  obtain ⟨b,w,rfl,h3,h4⟩ := strip v 1 h1 h2
  obtain ⟨c,p,rfl,h5,h6⟩ := strip w 2 h3 h4
  obtain ⟨d,q,rfl,h7,h8⟩ := strip p 3 h5 h6
  obtain ⟨e,r,rfl,h9,h10⟩ := strip q 4 h7 h8
  obtain ⟨f,s,rfl,h11,h12⟩ := strip r 5 h9 h10
  obtain ⟨g,l,rfl,_,h14⟩ := strip s 6 h11 h12
  have hl : l=[] := by
    cases l with
    | nil => rfl
    | cons i l => have := h14 i (by simp); omega
  subst l
  simp only [List.append_nil,trace_append,trace_run] at ht
  simp only [← merge_assoc] at ht
  have hv := loop_rotate ht
  have hr : merge (ray (dir 6) g) (ray (dir 0) a) = ray (dir 0) ((a:ℤ)+g) := by
    have hg : dir 6 = ⟨1,0,0⟩ := rfl
    have ha : dir 0 = ⟨1,0,0⟩ := rfl
    simp [hg,ha,merge,ray,add_comm]
  simp only [← merge_assoc] at hv
  rw [hr] at hv
  simp only [merge_assoc] at hv
  have he := hex_identity _ _ _ _ _ _ _ hv
  refine ⟨(a:ℤ)+g+c-2*e, (a:ℤ)+g-c, (a:ℤ)+g-d, ?_⟩
  simpa only [List.length_append,List.length_replicate,List.length_nil,
    Nat.cast_add,Nat.cast_zero,add_zero,add_assoc,add_left_comm,add_comm] using he

end GroemerDisks
end

