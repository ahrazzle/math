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

-- The cover with the two endpoint definitions written out.
theorem checked_cover (n T : ℤ) (hn : 143 ≤ n)
    (hl : 6*(n/12+1)^2*(n-8*(n/12)-10) - 6*n + 9*(n+2) ≤ T)
    (hu : T ≤ (n+8)/3*((n+9)/3)*((n+10)/3)) :
    ∃ a b c : ℤ, 2 ≤ a ∧ 1 ≤ b ∧ 2 ≤ c ∧ a+b+c = n-1 ∧
      Gap a b c ((a+3)*(b+3)*(c+3)-T) :=
  upper_cover hn hl hu

#print UpperSpectrum.Gap
#print axioms UpperSpectrum.top_interval
#print axioms UpperSpectrum.stair_block
#print axioms UpperSpectrum.fixed_interval
#print axioms checked_band
#print axioms checked_cover
#print axioms UpperSpectrum.cover_gap
#print axioms UpperSpectrum.cover_parameters
#print axioms UpperSpectrum.upper_cover
#print axioms UpperSpectrum.finite_cover
#print axioms UpperSpectrum.asymptotic_cover
#print axioms UpperSpectrum.cover_top
#print axioms UpperSpectrum.cover_band
#print axioms UpperSpectrum.FiniteCover.dist
#print axioms UpperSpectrum.FiniteCover.assoc
#print axioms UpperSpectrum.FiniteCover.swap
#print axioms UpperSpectrum.FiniteCover.cancel
#print axioms UpperSpectrum.FiniteCover.equal
#print axioms UpperSpectrum.FiniteCover.mc
#print axioms UpperSpectrum.FiniteCover.divide
#print axioms UpperSpectrum.FiniteCover.between
#print axioms UpperSpectrum.FiniteCover.diff
#print axioms UpperSpectrum.FiniteCover.join
#print axioms UpperSpectrum.FiniteCover.pair
#print axioms UpperSpectrum.FiniteCover.triple
#print axioms UpperSpectrum.FiniteCover.four_bound
#print axioms UpperSpectrum.FiniteCover.evenMiss
#print axioms UpperSpectrum.FiniteCover.first_gaps
#print axioms UpperSpectrum.FiniteCover.top_interval
#print axioms UpperSpectrum.FiniteCover.step_height
#print axioms UpperSpectrum.FiniteCover.stair_block
#print axioms UpperSpectrum.FiniteCover.fixed_interval
#print axioms UpperSpectrum.FiniteCover.evenCover
#print axioms UpperSpectrum.FiniteCover.period
#print axioms UpperSpectrum.FiniteCover.vp
#print axioms UpperSpectrum.FiniteCover.vs
#print axioms UpperSpectrum.FiniteCover.vm
#print axioms UpperSpectrum.FiniteCover.unpack
#print axioms UpperSpectrum.FiniteCover.vl
#print axioms UpperSpectrum.FiniteCover.ve
#print axioms UpperSpectrum.FiniteCover.strip
#print axioms UpperSpectrum.FiniteCover.fits
#print axioms UpperSpectrum.FiniteCover.group
#print axioms UpperSpectrum.FiniteCover.hit
#print axioms UpperSpectrum.FiniteCover.tip
#print axioms UpperSpectrum.FiniteCover.block
#print axioms UpperSpectrum.FiniteCover.overlap
#print axioms UpperSpectrum.FiniteCover.row143
#print axioms UpperSpectrum.FiniteCover.row144
#print axioms UpperSpectrum.FiniteCover.row145
#print axioms UpperSpectrum.FiniteCover.row146
#print axioms UpperSpectrum.FiniteCover.row147
#print axioms UpperSpectrum.FiniteCover.row148
#print axioms UpperSpectrum.FiniteCover.row149
#print axioms UpperSpectrum.FiniteCover.row150
#print axioms UpperSpectrum.FiniteCover.row151
#print axioms UpperSpectrum.FiniteCover.row152
#print axioms UpperSpectrum.FiniteCover.row153
#print axioms UpperSpectrum.FiniteCover.row154
#print axioms UpperSpectrum.FiniteCover.row155
#print axioms UpperSpectrum.FiniteCover.row156
#print axioms UpperSpectrum.FiniteCover.row157
#print axioms UpperSpectrum.FiniteCover.row158
#print axioms UpperSpectrum.FiniteCover.row159
#print axioms UpperSpectrum.FiniteCover.row160
#print axioms UpperSpectrum.FiniteCover.row161
#print axioms UpperSpectrum.FiniteCover.row162
#print axioms UpperSpectrum.FiniteCover.row163
#print axioms UpperSpectrum.FiniteCover.row164
#print axioms UpperSpectrum.FiniteCover.row165
#print axioms UpperSpectrum.FiniteCover.row166
#print axioms UpperSpectrum.FiniteCover.uniqueFloor
#print axioms UpperSpectrum.FiniteCover.exactRange
#print axioms UpperSpectrum.FiniteCover.floorCert
#print axioms UpperSpectrum.FiniteCover.fullRow
#print axioms UpperSpectrum.FiniteCover.byResidue
#print axioms UpperSpectrum.FiniteCover.upper_cover
#print axioms UpperSpectrum.FiniteCover.finite_cover
#print axioms UpperSpectrum.FiniteCover.asymptotic_cover
#print axioms UpperSpectrum.FiniteCover.nonempty
#print axioms UpperSpectrum.FiniteCover.balanced_top
