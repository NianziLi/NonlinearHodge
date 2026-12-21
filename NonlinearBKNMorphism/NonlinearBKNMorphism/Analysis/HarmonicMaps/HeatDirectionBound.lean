import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFiniteBochner
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatImageBounds
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic

open CompactRealFormMetricDescent
open private directional_bound from NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatImageBounds
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {X E Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {m : Y → Bil F} {u : X × ℝ → Y} {e q : X × ℝ → ℝ} {I : Set ℝ}

/-- Pointwise bounds for the coordinate derivatives of a metric heat flow
in any source and target charts containing the given point. -/
theorem MetricHeatFlowOn.direction_bound (H : MetricHeatFlowOn g m u e q I)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (p : X) (y : Y) {x : E} {t R : ℝ} (hx : x ∈ (chartAt E p).target) (ht : t ∈ I)
    (hy : u ((chartAt E p).symm x,t) ∈ (chartAt F y).source)
    (he : e ((chartAt E p).symm x,t) ≤ R) (hq : q ((chartAt E p).symm x,t) ≤ R) :
    let U := fun z : E × ℝ => chartAt F y (u ((chartAt E p).symm z.1,z.2))
    (∀ v : E, metricInChart m y (U (x,t)) (fderiv ℝ U (x,t) (v,0)) (fderiv ℝ U (x,t) (v,0))
      ≤ metricInChart g p x v v * R) ∧
    metricInChart m y (U (x,t)) (fderiv ℝ U (x,t) (0,1)) (fderiv ℝ U (x,t) (0,1)) ≤ R := by
  intro U
  obtain ⟨c,hc,-,heq,hqq⟩ := H.equation p y (x,t) ⟨hx,ht⟩ hy
  refine ⟨?_,hqq.symm.le.trans hq⟩
  intro v
  have hp := chart_positive hg.2.1 p hx
  have hn : 0 ≤ metricInChart g p x v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (hp v hv).le
  let L := (fderiv ℝ U (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hr := chart_positive hm.2.1 y ((chartAt F y).map_source hy)
  exact (directional_bound _ _ L c hp hr hc.expand v).trans
    (mul_le_mul_of_nonneg_left (heq.symm.le.trans he) hn)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
