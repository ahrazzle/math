module
public import HexagonForms.Algebra

/-! Right gcd by minimizing the norm of a left linear combination. -/
@[expose] public section
namespace HexagonForms

set_option maxHeartbeats 1400000

theorem round_one (x : ℤ) {d : ℤ} (hd : 0 < d) :
    ∃ k : ℤ, -d ≤ x - 2*d*k ∧ x - 2*d*k ≤ d := by
  refine ⟨(x+d)/(2*d),?_⟩
  have he := Int.emod_add_mul_ediv (x+d) (2*d)
  have hp : 0 < 2*d := by omega
  have hlo := Int.emod_nonneg (x+d) hp.ne'
  have hhi := Int.emod_lt_of_pos (x+d) hp
  omega

theorem round_pair (x y : ℤ) {d : ℤ} (hd : 0 < d) :
    ∃ a b : ℤ, 16*((x-d*a)^2+(x-d*a)*(y-d*b)+(y-d*b)^2) ≤ 7*d^2 := by
  obtain ⟨b,hb,hb'⟩ := round_one (2*y) hd
  obtain ⟨a,ha,ha'⟩ := round_one (2*x+y-d*b) hd
  have h : ∀ z : ℤ, -d ≤ z → z ≤ d → z^2 ≤ d^2 := by
    intro z hl hr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ d+z by omega)]
  exact ⟨a,b,by nlinarith only [h _ hb hb', h _ ha ha']⟩

theorem approx (p : Q) {d : ℤ} (hd : 0 < d) :
    ∃ a : Q, norm (p - sc d * a) < d^2 := by
  obtain ⟨x,y,h⟩ := round_pair p.x p.y hd
  obtain ⟨u,v,k⟩ := round_pair p.u p.v hd
  refine ⟨⟨x,y,u,v⟩, ?_⟩
  simp [norm,sc]
  nlinarith only [h,k,sq_pos_of_pos hd]

theorem division (p q : Q) (h : 0 < norm q) :
    ∃ a : Q, norm (p-a*q) < norm q := by
  obtain ⟨a,ha⟩ := approx (p*bar q) h
  have e : (p-a*q)*bar q = p*bar q - sc (norm q)*a := by
    rw [qsub,assoc,norm_right,cent]
  rw [← e,norm_mul,norm_bar,pow_two] at ha
  exact ⟨a,lt_of_mul_lt_mul_right ha h.le⟩

def Span (p q x : Q) := ∃ a b : Q, x = a*p + b*q

theorem in_left (p q : Q) : Span p q p := by
  exact ⟨sc 1, sc 0, by ext <;> simp [sc]⟩

theorem in_right (p q : Q) : Span p q q := by
  exact ⟨sc 0, sc 1, by ext <;> simp [sc]⟩

theorem sub_span {p q x y : Q} (a : Q) (hx : Span p q x) (hy : Span p q y) :
    Span p q (x - a*y) := by
  obtain ⟨b,c,rfl⟩ := hx
  obtain ⟨d,e,rfl⟩ := hy
  refine ⟨b-a*d,c-a*e,?_⟩
  rw [dist, qsub, qsub, assoc, assoc]
  generalize b*p = u; generalize c*q = v
  generalize a*(d*p) = w; generalize a*(e*q) = t
  ext <;> simp only [add_x,add_y,add_u,add_v,sub_x,sub_y,sub_u,sub_v] <;> ring

theorem gcd_exists (p q : Q) (hp : 0 < norm p) :
    ∃ g : Q, 0 < norm g ∧ Span p q g ∧ (∃ a, p = a*g) ∧ (∃ b, q = b*g) := by
  classical
  let P (n : ℕ) := ∃ x, Span p q x ∧ 0 < norm x ∧ norm x = n
  have nonempty : ∃ n, P n := ⟨(norm p).natAbs,p,in_left p q,hp,
    (Int.natAbs_of_nonneg hp.le).symm⟩
  obtain ⟨g,hg,hpos,he⟩ := Nat.find_spec nonempty
  have divides : ∀ x, Span p q x → ∃ b, x = b*g := by
    intro x hx
    obtain ⟨b,hb⟩ := division x g hpos
    have hz : norm (x-b*g) = 0 := by
      by_contra h
      have h1 := norm_nonneg (x-b*g)
      have h2 : P (norm (x-b*g)).natAbs :=
        ⟨_, sub_span b hx hg, by omega, (Int.natAbs_of_nonneg h1).symm⟩
      have h3 := Nat.find_min' nonempty h2
      omega
    have hq := norm_zero hz
    exact ⟨b, Q.ext (by have := congrArg Q.x hq; simp only [sc,sub_x] at this; omega)
      (by have := congrArg Q.y hq; simp only [sc,sub_y] at this; omega)
      (by have := congrArg Q.u hq; simp only [sc,sub_u] at this; omega)
      (by have := congrArg Q.v hq; simp only [sc,sub_v] at this; omega)⟩
  exact ⟨g,hpos,hg,divides p (in_left p q),divides q (in_right p q)⟩

end HexagonForms
