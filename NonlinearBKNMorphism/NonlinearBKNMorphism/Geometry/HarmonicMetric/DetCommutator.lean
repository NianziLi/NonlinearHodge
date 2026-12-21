import NonlinearBKNMorphism.Geometry.HarmonicMetric.DetVelocity
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Cyclicity of the determinant differential at the identity

Differentiate Sylvester's determinant identity on the two complex lines
through the identity in the directions AB and BA.
-/

noncomputable section
namespace NonlinearBKNMorphism.HarmonicMetric.DetMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]

private theorem detD_line (A : E →L[ℂ] E) :
    HasDerivAt (fun t : ℂ => LinearMap.det (ContinuousLinearMap.id ℂ E + t • A).toLinearMap)
      (detD E A) 0 := by
  have ht : HasDerivAt (fun t : ℂ => ContinuousLinearMap.id ℂ E + t • A) A 0 := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' (0 : ℂ)).smul_const A).const_add (ContinuousLinearMap.id ℂ E))
  exact (differentiable_det (ContinuousLinearMap.id ℂ E)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 ht (by simp)

theorem detD_comm (A B : E →L[ℂ] E) : detD E (A.comp B) = detD E (B.comp A) := by
  have h (t : ℂ) :
      LinearMap.det (ContinuousLinearMap.id ℂ E + t • A.comp B).toLinearMap =
        LinearMap.det (ContinuousLinearMap.id ℂ E + t • B.comp A).toLinearMap := by
    let b := Module.finBasis ℂ E
    change LinearMap.det (LinearMap.id + t • A.toLinearMap.comp B.toLinearMap) =
      LinearMap.det (LinearMap.id + t • B.toLinearMap.comp A.toLinearMap)
    simp only [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
      map_smul, LinearMap.toMatrix_comp b b b]
    simpa only [Matrix.smul_mul, Matrix.mul_smul] using Matrix.det_one_add_mul_comm
      (t • LinearMap.toMatrix b b A.toLinearMap) (LinearMap.toMatrix b b B.toLinearMap)
  have d := detD_line (A.comp B)
  simp_rw [h] at d
  exact d.unique (detD_line (B.comp A))

end NonlinearBKNMorphism.HarmonicMetric.DetMetric
