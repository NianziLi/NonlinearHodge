import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolumeCharts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory TopologicalSpace Set Metric
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow.Parabolic Hadamard CompactRealFormMetricDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    {g : X → Bil E} {σ : Measure X}

/-- Restrict to a coordinate ball whose closure stays in the chart. The Riemannian
density is integrable there by continuity on the compact closed ball. -/
theorem locallyFiniteVolume (hg : IsSmoothRiemannianMetric E g)
    (hσ : IsRiemannianVolume σ g) : IsLocallyFiniteMeasure σ := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  refine ⟨fun x => ?_⟩
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  obtain ⟨r,hr,hK⟩ := nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds (c.map_source hx))
  let W := c.source ∩ c ⁻¹' ball (c x) r
  have hW : IsOpen W := c.isOpen_inter_preimage isOpen_ball
  refine ⟨W,hW.mem_nhds ⟨hx,mem_ball_self hr⟩,?_⟩
  rw [hσ x W hW.measurableSet inter_subset_left]
  let μ := (Module.finBasis ℝ E).addHaar
  have hi : IntegrableOn (volumeDensityInChart g x) (closedBall (c x) r) μ :=
    ((continuousOn_volumeDensityInChart hg x).mono hK).integrableOn_compact (isCompact_closedBall _ _)
  have hsub : c.target ∩ c.symm ⁻¹' W ⊆ closedBall (c x) r := by
    intro z hz
    have hb : c (c.symm z) ∈ ball (c x) r := hz.2.2
    rw [c.right_inv hz.1] at hb
    exact ball_subset_closedBall hb
  have hpos : 0 ≤ᵐ[μ.restrict (c.target ∩ c.symm ⁻¹' W)] volumeDensityInChart g x :=
    Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _
  exact (hasFiniteIntegral_iff_ofReal hpos).mp (hi.mono_set hsub).hasFiniteIntegral

theorem finiteVolume [CompactSpace X] (hg : IsSmoothRiemannianMetric E g)
    (hσ : IsRiemannianVolume σ g) : IsFiniteMeasure σ := by
  let _ := locallyFiniteVolume hg hσ
  exact ⟨isCompact_univ.measure_lt_top⟩

theorem sigmaFiniteVolume [SecondCountableTopology X] (hg : IsSmoothRiemannianMetric E g)
    (hσ : IsRiemannianVolume σ g) : SigmaFinite σ := by
  let _ := locallyFiniteVolume hg hσ
  exact sigmaFinite_of_locallyFinite

theorem sFiniteVolume [SecondCountableTopology X] (hg : IsSmoothRiemannianMetric E g)
    (hσ : IsRiemannianVolume σ g) : SFinite σ := by
  let _ := sigmaFiniteVolume hg hσ
  infer_instance

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
