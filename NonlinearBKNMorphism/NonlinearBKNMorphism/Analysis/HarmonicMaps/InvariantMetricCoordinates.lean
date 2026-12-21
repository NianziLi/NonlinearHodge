import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactRealFormMetricDescent
import NonlinearBKNMorphism.Analysis.HarmonicMaps.SmoothGeodesicSpray
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : M → E →L[ℝ] E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
/-- Coordinate change from a fixed chart to the tangent coordinates
of the new point, in both conventions used for the metric. -/
lemma chartDifferential_inverseChart (a : M) {x : E} (hx : x ∈ (chartAt E a).target) :
    let c := chartAt E a
    chartDifferential E E (fun y : E => c.symm y) x =
      tangentCoordChange 𝓘(ℝ,E) a (c.symm x) (c.symm x) := by
  let c := chartAt E a
  have he := (chartChange_hasFDerivAt (c.map_target hx)
    (mem_chart_source E (c.symm x))).fderiv
  rw [c.right_inv hx] at he
  exact he

lemma metricInChart_at_center (h : IsSmoothRiemannianMetric E g) (a : M) :
    ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a a) := by
  let c := chartAt E a
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro u
  rw [contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_univ]
  apply (h.2.2 a u v).congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source E a))] with x hx
  rw [chartDifferential_inverseChart a hx]
  rfl

/-- Smoothness of the tensor as a bilinear-map-valued function in
an arbitrary chart, including away from the center. -/
theorem metricInChart_smooth (h : IsSmoothRiemannianMetric E g) (a r : M)
    (ha : r ∈ (chartAt E a).source) :
    ContDiffAt ℝ ∞ (metricInChart g a) (chartAt E a r) := by
  let F := chartAt E r ∘ (chartAt E a).symm
  have hr := mem_chart_source E r
  have hf : ContDiffAt ℝ ∞ F (chartAt E a r) := contDiffAt_chartTransition ha hr
  have hh : ContDiffAt ℝ ∞ (metricInChart g r) (F (chartAt E a r)) := by
    rw [show F (chartAt E a r) = chartAt E r r by
      unfold F
      rw [Function.comp_apply,(chartAt E a).left_inv ha]]
    exact metricInChart_at_center h r
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) (chartAt E a r) := hf.fderiv_right (by simp)
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro u
  rw [contDiffWithinAt_clm_apply]
  intro v
  rw [contDiffWithinAt_univ]
  apply (((hh.comp _ hf).clm_apply (hd.clm_apply (contDiffAt_const (c := u)))).clm_apply
    (hd.clm_apply (contDiffAt_const (c := v)))).congr_of_eventuallyEq
  filter_upwards [metricInChart_change g ha hr] with y hy
  exact hy u v

end ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
end
