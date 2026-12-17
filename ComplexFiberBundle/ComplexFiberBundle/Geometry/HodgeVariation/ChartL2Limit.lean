import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Algebra.Lie.Basic

noncomputable section
open Complex LieAlgebra Filter Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Local square-integrable convergence tested in all linear coordinates. -/
def ChartL2Limit {L : Type*} [AddCommGroup L] [Module ℂ L]
    (U : Set ℂ) (f : ℕ → ℂ → L) (F : ℂ → L) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ l : L →ₗ[ℂ] ℂ,
    MemLp (l ∘ F) 2 (volume.restrict K) ∧
      Tendsto (fun n => lpNorm (fun z => l (f n z) - l (F z)) 2 (volume.restrict K))
        atTop (𝓝 0)

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
