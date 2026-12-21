import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolumeCharts

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource

open HeatFlow.Parabolic

/-- Coordinate change of the Riemannian density, in the same basis as
the reference Haar measure. This also holds for a singular linear map. -/
theorem density_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H K : Bil E} (L : E →L[ℝ] E)
    (h : ∀ v w, H v w = K (L v) (L w)) :
    chartVolumeDensity H = |L.det| * chartVolumeDensity K := by
  let b := Module.finBasis ℝ E
  let M := LinearMap.toMatrix b b L.toLinearMap
  have expand (x y : E) : K x y =
      ∑ i, b.repr x i * (∑ j, b.repr y j * K (b i) (b j)) := by
    calc
      K x y = K (∑ i, b.repr x i • b i) y := by rw [b.sum_repr]
      _ = ∑ i, b.repr x i * K (b i) y := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        apply congrArg (b.repr x i * ·)
        simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (K (b i)) (b.sum_repr y).symm
  have gram : metricGram H = M.transpose * (metricGram K * M) := by
    ext i j
    change H (b i) (b j) = _
    rw [h, expand, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.transpose_apply, Matrix.mul_apply]
    have m (u v) : M u v = b.repr (L (b v)) u := LinearMap.toMatrix_apply _ _ _ _ _
    rw [m]
    apply congrArg (b.repr (L (b i)) k * ·)
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [m]
    exact mul_comm _ _
  have hdet : M.det = L.det := LinearMap.det_toMatrix b L.toLinearMap
  have hd : (metricGram H).det = L.det ^ 2 * (metricGram K).det := by
    rw [gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet]
    ring
  rw [chartVolumeDensity, hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
