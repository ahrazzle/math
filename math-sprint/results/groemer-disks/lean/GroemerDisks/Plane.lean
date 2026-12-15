module
public import GroemerDisks.Limit
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
noncomputable section
namespace GroemerDisks.Plane
open Real
open scoped ComplexConjugate
set_option maxHeartbeats 2500000

/-! The plane is ℂ with its usual metric. For consecutive oriented edges,
the turn is the principal argument of the product of the second by the
conjugate of the first. A positive determinant selects (0,π). -/

def det (u v : ℂ) := u.re*v.im - u.im*v.re
def turn (u v : ℂ) := (conj u * v).arg
def corner (u v : ℂ) := π - turn u v

theorem det_im (u v : ℂ) : det u v = (conj u * v).im := by
  simp [det,Complex.mul_im]
  ring

theorem turn_bounds {u v : ℂ} (h : 0 < det u v) :
    0 < turn u v ∧ turn u v < π := by
  rw [det_im] at h
  unfold turn
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le)
    (fun hz => h.ne (Complex.arg_eq_zero_iff.mp hz.symm).2.symm),
    Complex.arg_lt_pi_iff.mpr (.inr h.ne')⟩

theorem corner_pos {u v : ℂ} (h : 0 < det u v) :
    0 < corner u v := sub_pos.mpr (turn_bounds h).2

theorem turn_class {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (turn u v : Angle) = -(u.arg : Angle) + v.arg := by
  unfold turn
  rw [Complex.arg_mul_coe_angle (by simpa using hu) hv,Complex.arg_conj_coe_angle]

theorem det_sine (u v : ℂ) : ‖u‖*‖v‖*sin (corner u v) = det u v := by
  have h := Complex.norm_mul_sin_arg (conj u * v)
  rw [norm_mul,Complex.norm_conj] at h
  rw [corner,sin_pi_sub,turn,det_im,h]

theorem det_cycle {u v w : ℂ} (hc : u+v+w=0) : det v w=det u v ∧ det w u=det u v := by
  have hw : w= -(u+v) := by rw [← neg_eq_iff_add_eq_zero.mpr hc]
  rw [hw]
  simp only [det,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im]
  constructor <;> ring

theorem corner_sum {u v w : ℂ} (hc : u+v+w=0) (h : 0 < det u v) :
    corner u v + corner v w + corner w u = π := by
  obtain ⟨h1,h2⟩ := det_cycle hc
  have hx := turn_bounds h
  have hy := turn_bounds (h1.symm ▸ h : 0 < det v w)
  have hz := turn_bounds (h2.symm ▸ h : 0 < det w u)
  have hu : u ≠ 0 := by rintro rfl; simp [det] at h
  have hv : v ≠ 0 := by rintro rfl; simp [det] at h
  have hw : w ≠ 0 := by rintro rfl; simp [det] at h1; simp [det] at h; linarith
  have ha : ((turn u v + turn v w + turn w u : ℝ) : Angle)=0 := by
    rw [Angle.coe_add,Angle.coe_add,turn_class hu hv,turn_class hv hw,turn_class hw hu]
    abel
  obtain ⟨n,hn⟩ := Angle.coe_eq_zero_iff.mp ha
  rw [zsmul_eq_mul] at hn
  have hl : 0 < (n:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (n:ℝ)*(2*π)) (by positivity)
  have hr : (n:ℝ) < 2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*π by positivity)
    linarith [pi_pos]
  have ht : (0:ℤ) < n := by exact_mod_cast hl
  have hs : n < 2 := by exact_mod_cast hr
  rw [show n=1 by omega,Int.cast_one] at hn
  unfold corner
  linarith

/-- A counterclockwise triangle based at the origin. The edge u is
opposite a largest angle. The two other edges can occur in either order. -/
structure Tri where
  u : ℂ
  v : ℂ
  w : ℂ
  close : u+v+w=0
  pos : 0 < det u v
  su : 2 ≤ ‖u‖
  sv : 2 ≤ ‖v‖
  sw : 2 ≤ ‖w‖
  xy : corner w u ≤ corner v w
  xz : corner u v ≤ corner v w

namespace Tri
variable (t : Tri)

def X := corner t.v t.w
def Y := corner t.w t.u
def Z := corner t.u t.v
def D := ‖t.u‖*‖t.v‖*‖t.w‖ / det t.u t.v

theorem posvw : 0 < det t.v t.w := by rw [(det_cycle t.close).1]; exact t.pos
theorem poswu : 0 < det t.w t.u := by rw [(det_cycle t.close).2]; exact t.pos
theorem dpos : 0 < t.D := by
  exact div_pos (mul_pos (mul_pos (by linarith [t.su]) (by linarith [t.sv]))
    (by linarith [t.sw])) t.pos

theorem sine_law :
    t.D*sin t.X=‖t.u‖ ∧ t.D*sin t.Y=‖t.v‖ ∧ t.D*sin t.Z=‖t.w‖ := by
  have hd := t.pos.ne'
  have hx := det_sine t.v t.w
  have hy := det_sine t.w t.u
  have hz := det_sine t.u t.v
  rw [(det_cycle t.close).1] at hx
  rw [(det_cycle t.close).2] at hy
  unfold D X Y Z
  refine ⟨?_,?_,?_⟩
  · field_simp
    linear_combination ‖t.u‖ * hx
  · field_simp
    linear_combination ‖t.v‖ * hy
  · field_simp
    linear_combination ‖t.w‖ * hz

theorem sum : t.X + t.Y + t.Z = π := by
  unfold X Y Z
  linarith [corner_sum t.close t.pos]

def face : Face where
  x := t.X
  y := max t.Y t.Z
  z := min t.Y t.Z
  diam := t.D
  xy := max_le t.xy t.xz
  yz := (min_le_left _ _).trans (le_max_left _ _)
  hz := lt_min (corner_pos t.poswu) (corner_pos t.pos)
  sum := by rcases le_total t.Y t.Z with h|h
            · rw [min_eq_left h,max_eq_right h]; linarith [t.sum]
            · rw [min_eq_right h,max_eq_left h,t.sum]
  hd := t.dpos
  short := by
    rcases le_total t.Y t.Z with h|h
    · rw [min_eq_left h,t.sine_law.2.1]; exact t.sv
    rw [min_eq_right h,t.sine_law.2.2]; exact t.sw

def tile : Tile := ⟨t.face,scale*t.u.arg,decide (t.Y ≤ t.Z)⟩

theorem lengths :
    t.face.a = ‖t.u‖ ∧
    (if t.tile.flip then t.face.c else t.face.b) = ‖t.v‖ ∧
    (if t.tile.flip then t.face.b else t.face.c) = ‖t.w‖ := by
  refine ⟨t.sine_law.1,?_⟩
  by_cases h : t.Y ≤ t.Z
  · simp [tile,face,Face.c,Face.b,h,t.sine_law.2.1,t.sine_law.2.2]
  simp [tile,face,Face.c,Face.b,h,max_eq_left (le_of_not_ge h),min_eq_right (le_of_not_ge h),
    t.sine_law.2.1,t.sine_law.2.2]

theorem bc : t.face.b*t.face.c = ‖t.v‖*‖t.w‖ := by
  rw [← t.lengths.2.1,← t.lengths.2.2]
  split <;> ring

theorem area : t.face.area=det t.u t.v / 2 := by
  rw [Face.area,t.bc]
  change ‖t.v‖*‖t.w‖/2 * sin (corner t.v t.w) = _
  linarith [det_sine t.v t.w,(det_cycle t.close).1]

theorem sharp :
    t.face.Equi ↔ ‖t.u‖=2 ∧ ‖t.v‖=2 ∧ ‖t.w‖=2 := by
  constructor
  · intro h
    rw [← t.lengths.1,← t.lengths.2.1,← t.lengths.2.2,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
    simp
  rintro ⟨hu,hv,hw⟩
  have he : t.face.a=2 ∧ t.face.b=2 ∧ t.face.c=2 := by
    have hh := t.lengths
    rw [hu,hv,hw] at hh
    split at hh <;> tauto
  obtain ⟨ha,hb,hc⟩ := he
  have hx : t.face.x=π/3 := by
    have h := t.face.coslaw
    rw [ha,hb,hc] at h
    apply injOn_cos ⟨t.face.xpos.le,t.face.xpi.le⟩ ⟨by positivity,by linarith [pi_pos]⟩
    rw [cos_pi_div_three]
    linarith
  have h1 := t.face.xy
  have h2 := t.face.yz
  have h3 := t.face.sum
  exact ⟨hx,by linarith,by linarith,ha,hb,hc⟩

theorem offsets :
    t.tile.u=1-scale*t.Z ∧ t.tile.v=scale*t.Y-1 := by
  by_cases h : t.Y ≤ t.Z
  · simp [Tile.u,Tile.v,tile,face,h]
  simp [Tile.u,Tile.v,tile,face,h,max_eq_left (le_of_not_ge h),min_eq_right (le_of_not_ge h)]

/-- Explicit headings with the second and third obtained by CCW turns. -/
theorem word : t.tile.word =
    [⟨scale*t.u.arg,‖t.u‖⟩,⟨scale*(t.u.arg + turn t.u t.v),‖t.v‖⟩,
    ⟨scale*(t.u.arg + turn t.u t.v + turn t.v t.w),‖t.w‖⟩] := by
  have hh : t.tile.h=scale*t.u.arg := rfl
  rw [Tile.word,hh,t.offsets.1,t.offsets.2]
  rw [show t.tile.f=t.face by rfl]
  rw [t.lengths.1,t.lengths.2.1,t.lengths.2.2]
  have ht := congrArg (scale * ·) t.sum
  simp only [List.cons.injEq,Ray.mk.injEq,and_true,true_and]
  unfold X Y Z corner at *
  constructor <;> linarith [scale_pi]

end Tri

theorem tri_rotate (u v w : ℂ) (hc : u+v+w=0) (hp : 0 < det u v)
    (hu : 2 ≤ ‖u‖) (hv : 2 ≤ ‖v‖) (hw : 2 ≤ ‖w‖) :
    ∃ t : Tri, [t.u,t.v,t.w]=[u,v,w] ∨ [t.u,t.v,t.w]=[v,w,u] ∨ [t.u,t.v,t.w]=[w,u,v] := by
  have h1 : 0 < det v w := by rw [(det_cycle hc).1]; exact hp
  have h2 : 0 < det w u := by rw [(det_cycle hc).2]; exact hp
  have ha : v+w+u=0 := by rw [add_comm,← add_assoc,hc]
  have hb : w+u+v=0 := by rw [add_assoc,add_comm,hc]
  rcases le_total (corner w u) (corner v w) with h|h
  · rcases le_total (corner u v) (corner v w) with g|g
    · exact ⟨⟨u,v,w,hc,hp,hu,hv,hw,h,g⟩,.inl rfl⟩
    exact ⟨⟨w,u,v,hb,h2,hw,hu,hv,g,h.trans g⟩,.inr (.inr rfl)⟩
  rcases le_total (corner u v) (corner w u) with g|g
  · exact ⟨⟨v,w,u,ha,h1,hv,hw,hu,g,h⟩,.inr (.inl rfl)⟩
  exact ⟨⟨w,u,v,hb,h2,hw,hu,hv,h.trans g,g⟩,.inr (.inr rfl)⟩

theorem from_points (p q r : ℂ) (h : 0 < det (q-p) (r-p))
    (hpq : 2 ≤ dist q p) (hqr : 2 ≤ dist r q) (hrp : 2 ≤ dist p r) :
    ∃ t : Tri, [t.u,t.v,t.w]=[q-p,r-q,p-r] ∨ [t.u,t.v,t.w]=[r-q,p-r,q-p] ∨
      [t.u,t.v,t.w]=[p-r,q-p,r-q] := by
  simp only [dist_eq_norm] at hpq hqr hrp
  have hh : det (q-p) (r-q) = det (q-p) (r-p) := by
    simp only [det,Complex.sub_re,Complex.sub_im]
    ring
  exact tri_rotate _ _ _ (by abel) (hh.symm ▸ h) hpq hqr hrp

end GroemerDisks.Plane
end

