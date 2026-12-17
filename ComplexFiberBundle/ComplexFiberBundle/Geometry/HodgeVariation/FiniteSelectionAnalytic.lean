import ComplexFiberBundle.Geometry.HodgeVariation.FiniteHolomorphicSelection
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section
open Set Filter Topology

namespace ComplexFiberBundle.Geometry.HodgeVariation

/-- A real differentiable selection from finitely many holomorphic maps
on an open set is holomorphic there. -/
theorem finite_selection_differentiableOn {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Finite ι] {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℝ f U) (g : ι → E → F)
    (hg : ∀ i, DifferentiableOn ℂ (g i) U) (he : ∀ y ∈ U, ∃ i, f y = g i y) :
    DifferentiableOn ℂ f U := by
  intro x hx
  exact (finite_selection_complex (hf.differentiableAt (hU.mem_nhds hx)) g
    (fun i => (hg i).differentiableAt (hU.mem_nhds hx)) ((hU.eventually_mem hx).mono he)
    ).differentiableWithinAt

/-- In finite-dimensional complex coordinates and with a complete target,
the selected function has a convergent complex power series at every
point of its domain. -/
theorem finite_selection_analyticOnNhd {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] [Finite ι]
    {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℝ f U) (g : ι → E → F)
    (hg : ∀ i, DifferentiableOn ℂ (g i) U) (he : ∀ y ∈ U, ∃ i, f y = g i y) :
    AnalyticOnNhd ℂ f U :=
  NonlinearHodge.PaperGeometry.MultiComplexRegularity.differentiableOn_analyticOnNhd hU
    (finite_selection_differentiableOn hU hf g hg he)

end ComplexFiberBundle.Geometry.HodgeVariation
end

