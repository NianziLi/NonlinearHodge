import NonlinearBKNMorphism.Geometry.HodgeVariation.TrimmedDiskCohomology
import NonlinearBKNMorphism.Geometry.HodgeVariation.DiskCocycleParameters
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

set_option maxHeartbeats 2400000

variable {ι : Type} [Fintype ι]

namespace TrimmedAtlas
variable (T : TrimmedAtlas ι)


/-- Both the local smooth splitting of every cocycle and the
finite dimensional obstruction space follow from finite analytic
transition data and subordinate weights. -/
theorem disk_cohomology (hχ : T.SharedWeights) :
    (∃ A : ι → ↥T.cocycles →L[ℂ] C(↥Disk,ℂ),
      (∀ u i, ContDiffOn ℝ ∞ (fun z => lookup (A i) z u) (ball (0:ℂ) 1)) ∧
      ∀ u i j z, z ∈ T.K i j →
        lookup (A i) z u - T.g i j z * lookup (A j) (T.w i j z) u = T.get i j z u.val) ∧
    FiniteDimensional ℂ T.H1 ∧
    ∃ V : Submodule ℂ ↥T.cocycles, FiniteDimensional ℂ V ∧
      IsCompl (LinearMap.range T.delta.toLinearMap) V ∧
      Function.Surjective (fun z : (ι → DiskAlgebra) × V => T.delta z.1 + z.2.val) ∧
      (Function.Injective T.delta → ∃ L : ((ι → DiskAlgebra) × V) ≃L[ℂ] ↥T.cocycles,
        ∀ z, L z = T.delta z.1 + z.2.val) := by
  refine ⟨⟨fun i => (T.weightedLift i).A,?_,?_⟩,T.finite_cohomology,T.complementary_parameters⟩
  · intro u i
    have h : ContDiffOn ℝ ∞ (T.weightedValue u i) (ball (0:ℂ) 1) :=
      fun z hz => (T.weighted_smooth u i (mem_ball_zero_iff.mp hz)).contDiffWithinAt
    apply h.congr
    intro z hz
    rw [lookup_mem _ (ball_subset_closedBall hz),T.weighted_formula]
  · intro u i j z hz
    rw [lookup_mem _ (T.sub i j hz),
      lookup_mem _ (mem_closedBall_zero_iff.mpr (T.inner i j z hz).le),
      T.weighted_formula,T.weighted_formula]
    exact T.weighted_solution hχ u i j hz

end TrimmedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
