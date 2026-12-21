import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactBaseEnergyVariation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.IntegratedHeatBalance
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow.Parabolic CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u

variable {S : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] [CompactSpace S.carrier]
  [MeasurableSpace S.model] [BorelSpace S.model]
  [MeasurableSpace S.carrier] [BorelSpace S.carrier]
  {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [FiniteDimensional ℝ F]

local instance : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model

/-- Energy dissipation on all positive time slabs. No assumption on
the size of the initial energy or on the behavior at infinity is needed. -/
theorem equivariantHeatDissipation [SimplyConnectedSpace D]
    (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {om : S.carrier → Bil S.model} (hom : IsKahler om) {ν : Measure S.carrier}
    {h : Y → Bil F} (hh : IsSmoothRiemannianMetric F h)
    {u : D × ℝ → Y} {e q : S.carrier × ℝ → ℝ}
    (pe : ∀ z, 0 ≤ e z) (pq : ∀ z, 0 ≤ q z) :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    letI := realManifold (S := S) hπ
    letI : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
    IsRiemannianVolume ν (metric (S := S) id om) →
    (∀ r : ℝ, 1 < r → MetricHeatFlow (metric (S := S) π om) h
      (fun z => u (z.1,z.2+r)) (fun z => e (π z.1,z.2+r)) (fun z => q (π z.1,z.2+r))) →
    (∀ γ : deckGroup π, ∃ L : Y → Y, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L ∧
      (∀ r v w, h (L r) (chartDifferential F F L r v) (chartDifferential F F L r w) = h r v w) ∧
      ∀ x t, 0 < t → u (γ • x,t) = L (u (x,t))) →
    Dissipation ν e q := by
  let : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := realManifold (S := S) hπ
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  intro hν H he
  have : IsFiniteMeasure ν := finiteVolume (base_smooth (S := S) hom) hν
  refine dissipation_of_windows pe pq ?_
  intro r hr
  have hv := compactBaseEnergyVariation (S := S) hπ surj hom hh
    (u := fun z => u (z.1,z.2+r)) (e := fun z => e (z.1,z.2+r))
    (q := fun z => q (z.1,z.2+r)) hν (H r hr) (by
      intro γ
      obtain ⟨L,hL,hi,heq⟩ := he γ
      exact ⟨L,hL,hi,fun x t ht => heq x (t+r) (by linarith [ht.1])⟩)
  exact ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,fun t ht => (hv.2.2.2.2 t ht).2.2⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
