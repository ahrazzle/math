module
import UpperSpectrum
open UpperSpectrum

theorem checked_band (S B K T : ℤ) (hB : 6 ≤ B) (hK : 3 ≤ K)
    (hfit : K ≤ S/2) (hs : S-1 ≤ K*K)
    (hl : B*(K+2)*(S-K+4) ≤ T)
    (hu : T ≤ B*((S/2+3)*(S-S/2+3)))
    (hres : (¬ B ∣ T+1) ∧ (¬ B ∣ T+2) ∨ B*((S/2+3)*(S-S/2+3))-T ≤ 2) :
    ∃ a b c : ℤ, 2 ≤ a ∧ 1 ≤ b ∧ 2 ≤ c ∧ a+b+c = S+B-2-1 ∧
      Gap a b c ((a+3)*(b+3)*(c+3)-T) :=
  fixed_interval hB hK hfit hs hl hu hres

#print UpperSpectrum.Gap
#print axioms UpperSpectrum.top_interval
#print axioms UpperSpectrum.stair_block
#print axioms UpperSpectrum.fixed_interval
#print axioms checked_band
