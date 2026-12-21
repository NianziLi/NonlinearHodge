import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCurrentCoordinates
import NonlinearBKNMorphism.Analysis.HarmonicMaps.IntegrateEnergyVariation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatBaseRegularity

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (chartD)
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

/-- The first variation on a compact base for an equivariant harmonic
map heat flow. The squared norms have the regularity needed to
differentiate the total energy. -/
theorem compactBaseEnergyVariation [SimplyConnectedSpace D]
    (hπ : IsCoveringMap π) (surj : Function.Surjective π)
    {om : S.carrier → Bil S.model} (hom : IsKahler om) {ν : Measure S.carrier}
    {h : Y → Bil F} (hh : IsSmoothRiemannianMetric F h)
    {u : D × ℝ → Y} {e q : S.carrier × ℝ → ℝ} :
    letI : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
    letI := realManifold (S := S) hπ
    letI : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
    IsRiemannianVolume ν (metric (S := S) id om) →
    MetricHeatFlow (metric (S := S) π om) h u (fun p => e (π p.1,p.2)) (fun p => q (π p.1,p.2)) →
    (∀ γ : deckGroup π, ∃ L : Y → Y, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ L ∧
      (∀ r v w, h (L r) (chartDifferential F F L r v) (chartDifferential F F L r w) = h r v w) ∧
      ∀ x t, t ∈ Ioo (-1:ℝ) 1 → u (γ • x,t) = L (u (x,t))) →
    ContinuousOn e (univ ×ˢ Ioo (-1:ℝ) 1) ∧ ContinuousOn q (univ ×ˢ Ioo (-1:ℝ) 1) ∧
    ContinuousOn (fun p : S.carrier × ℝ => deriv (fun s => e (p.1,s)) p.2)
      (univ ×ˢ Ioo (-1:ℝ) 1) ∧
    (∀ x t, t ∈ Ioo (-1:ℝ) 1 → DifferentiableAt ℝ (fun s => e (x,s)) t) ∧
    ∀ t ∈ Ioo (-1:ℝ) 1, Integrable (fun s => deriv (fun r => e (s,r)) t) ν ∧
      Integrable (fun s => q (s,t)) ν ∧
      (∫ s, deriv (fun r => e (s,r)) t ∂ν) = -2 * (∫ s, q (s,t) ∂ν) := by
  let : ChartedSpace S.model D := liftedChartedSpace (S := S) hπ.isLocalHomeomorph
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := realManifold (S := S) hπ
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  let : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace S.model S.carrier
  intro hν H he
  obtain ⟨hc,hq,hd,hd'⟩ := heatBaseRegularity (S := S) hπ surj (e := e) (q := q)
    (metric_smooth (S := S) hπ hom) hh H
  refine ⟨hc,hq,hd,hd',?_⟩
  intro t ht
  obtain ⟨J,hJ⟩ := liftedHeatCurrent (S := S) hπ surj hom H he t ht
  exact integrateEnergyVariation (S := S) hπ surj hom hh (u := u) (e := e) (q := q)
    t ht hν H J hJ

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
end
