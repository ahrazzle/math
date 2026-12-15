module
import PerfectPolycubes

open MeasureTheory PerfectPolycubes

-- Restate the integral formula in terms of supremum and infimum of the height.
theorem audited_integral {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (p : Ω → System ι) (h : ∀ y, (feasible (p y)).Nonempty)
    (hm : ∀ i, Integrable (fun y => spanAt (p y) i) μ)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    (∫ y, sSup ((fun x => ∑ i, t i * x i) '' feasible (p y))
        - sInf ((fun x => ∑ i, t i * x i) '' feasible (p y)) ∂μ) =
    ∑ i, t i * (∫ y, spanAt (p y) i ∂μ) := integral_width μ p h hm t ht

#print axioms PerfectPolycubes.satisfies
#print axioms PerfectPolycubes.compact
#print axioms PerfectPolycubes.join
#print axioms PerfectPolycubes.meet
#print axioms PerfectPolycubes.extrema
#print axioms PerfectPolycubes.width_linear
#print axioms PerfectPolycubes.integral_width
#print axioms PerfectPolycubes.on_ray
#print axioms PerfectPolycubes.contraction
#print axioms PerfectPolycubes.size_bound
#print axioms audited_integral

