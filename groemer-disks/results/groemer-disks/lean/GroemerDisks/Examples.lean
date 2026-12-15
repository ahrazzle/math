module
public import GroemerDisks.Routes

@[expose] public section
noncomputable section
namespace GroemerDisks
open Real
set_option maxHeartbeats 2500000

/-! Explicit checks on two noncollinear examples, with and without a cut. -/
namespace Examples

def eqFace : Face where
  x := π/3
  y := π/3
  z := π/3
  diam := 4/√3
  xy := le_rfl
  yz := le_rfl
  hz := by positivity
  sum := by ring
  hd := by positivity
  short := by rw [sin_pi_div_three];field_simp;norm_num

def cell : Tile := ⟨eqFace,0,false⟩

theorem eqData : eqFace.Equi := by
  have h : eqFace.a=2 := by
    change 4/√3*sin (π/3)=2
    rw [sin_pi_div_three]
    field_simp
    norm_num
  exact ⟨rfl,rfl,rfl,h,h,h⟩

def triangular : Mesh 3 where
  tiles := [cell]
  removed := []
  first := ⟨0,2⟩
  rest := [⟨2,2⟩,⟨4,2⟩]
  r := 0
  paved := by
    have hu : cell.u=0 := by
      change 1-scale*(π/3)=0
      linarith [scale_pi]
    have hv : cell.v=0 := by
      change scale*(π/3)-1=0
      linarith [scale_pi]
    have h := Paved.cell cell
    rw [Tile.word,hu,hv] at h
    simpa [cell,eqData.2.2.2.1,eqData.2.2.2.2.1,eqData.2.2.2.2.2] using h
  cuts := by
    apply Cuts.start
    norm_num [exterior,chain,turnsFrom]
  paired := by
    refine ⟨_,?_,List.Perm.refl _⟩
    change EdgeGroups [(eqFace.a,π/3),(eqFace.b,π/3),(eqFace.c,π/3)]
    have h : π/3 ≤ π/2 := by linarith [pi_pos]
    exact .border (by positivity) h (.border (by positivity) h (.border (by positivity) h .empty))
  peels := .outside (by decide)
  euler := by decide

theorem triangular_sharp : triangular.Sharp 3 ∧ triangular.A+triangular.P=6+√3 := by
  have hs : triangular.Sharp 3 := by
    refine ⟨rfl,rfl,?_,?_⟩
    · norm_num [Mesh.P,Mesh.outline,border,stretchSum,triangular]
    intro a ha
    simp [triangular,faces,cell] at ha
    rw [ha];exact eqData
  have h := (triangular.value_iff 3 (by decide)).2.mpr hs
  exact ⟨hs,by rw [h];norm_num [candidate,alpha];ring⟩

def corner : Face where
  x := π/2
  y := π/4
  z := π/4
  diam := 2*√2
  xy := by linarith [pi_pos]
  yz := le_rfl
  hz := by positivity
  sum := by ring
  hd := by positivity
  short := by rw [sin_pi_div_four];linarith [rt2_sq]

def bent : Mesh 3 where
  tiles := []
  removed := [corner]
  first := ⟨0,2⟩
  rest := [⟨3,2⟩,⟨3/2,2⟩,⟨9/2,2⟩]
  r := 0
  paved := by
    have h := Paved.join (Paved.pair ⟨0,2⟩ le_rfl) (Paved.pair ⟨3/2,2⟩ le_rfl)
    norm_num [Ray.back] at h ⊢
    exact h
  cuts := by
    have h := Cuts.step (x:=9/4) (y:=9/4) (l:=[3/2]) corner le_rfl
      (Cuts.start _ (by norm_num))
    have hy : scale*corner.y=3/4 := by change scale*(π/4)=3/4;linarith [scale_pi]
    have hz : scale*(corner.x-π)= -3/2 := by change scale*(π/2-π)= -3/2;linarith [scale_pi]
    rw [hy, show scale*corner.z=3/4 from hy,hz] at h
    norm_num [exterior,chain,turnsFrom] at h ⊢
    exact .perm h (.cons _ (.swap _ _ _))
  paired := ⟨[],.empty,.refl _⟩
  peels := .outside (by decide)
  euler := by decide

theorem bent_values : bent.A=2 ∧ bent.P=4+2*√2 := by
  have hb : corner.b=2 := by
    change 2*√2*sin (π/4)=2
    rw [sin_pi_div_four]; linarith [rt2_sq]
  have ha : corner.a=2*√2 := by
    change 2*√2*sin (π/2)=_
    rw [sin_pi_div_two,mul_one]
  have hc : corner.c=2 := hb
  norm_num [Mesh.A,Mesh.P,Mesh.outline,faces,areaSum,stretchSum,border,Face.stretch,
    Face.area,bent,ha,hb,hc,show corner.x=π/2 from rfl]
  ring

end Examples

end GroemerDisks
end

