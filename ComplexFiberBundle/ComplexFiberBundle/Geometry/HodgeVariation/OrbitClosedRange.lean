import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem left_inverse (B : D →L[ℝ] E) (hi : Function.Injective B)
    (hc : IsClosed (range B)) :
    ∃ L : E →L[ℝ] D, Function.LeftInverse L B := by
  let K := LinearMap.range B.toLinearMap
  have hK : IsClosed (K : Set E) := hc
  let _ : CompleteSpace K := IsClosed.completeSpace_coe
  have hr : Function.Injective B.rangeRestrict :=
    fun _ _ h => hi (congrArg Subtype.val h)
  have hs : Function.Surjective B.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let e : D ≃L[ℝ] K := ContinuousLinearEquiv.ofBijective B.rangeRestrict
    (LinearMap.ker_eq_bot.mpr hr) (LinearMap.range_eq_top.mpr hs)
  refine ⟨e.symm.toContinuousLinearMap.comp K.orthogonalProjectionOnto,?_⟩
  intro x
  change e.symm (K.orthogonalProjectionOnto (e x)) = x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,e.symm_apply_apply]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
