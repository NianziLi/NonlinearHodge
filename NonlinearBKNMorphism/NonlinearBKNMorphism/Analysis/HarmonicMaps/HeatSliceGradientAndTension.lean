import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatMetricEstimates
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolumeCharts

/-!
# Local estimates for time-zero slices of harmonic map heat flow

This is the interior-estimate step of the argument for Theorem 5.16.
The source can be any finite-dimensional Riemannian manifold, in
particular the universal cover equipped with the lifted metric and its
Riemannian volume. Since the estimates are local, no equivariance
or reductivity hypothesis on the sequence of maps is needed.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
    {σ : Measure X} {g : X → Bil E}

/-- The estimate for every fixed target metric of nonpositive sectional
curvature. Both local geometric data sets are constructed here. -/
theorem heatSlices_of_NPC
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {h : Y → Bil F} (hg : IsSmoothRiemannianMetric E g)
    (hσ : IsRiemannianVolume σ g) (hn : Hadamard.NPC h) :
    HasHeatSliceEstimates σ hg h :=
  heatSlices_of_volumeCharts hg hn (volumeChartOfMetric hg hσ)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- For a complex reductive group and compact real form, construct the
symmetric space metric on the actual quotient, and prove the gradient
bound and vanishing tension for every heat sequence for this metric.
The bounds involve precisely the spatial maps at time zero. -/
theorem heatSliceGradientAndTension
    (hg : IsSmoothRiemannianMetric E g) (hσ : IsRiemannianVolume σ g)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace B G]
    [LieGroup 𝓘(ℂ,B) ∞ G] [IsTopologicalGroup G]
    (hG : IsComplexReductive B G) (K : Subgroup G) [ChartedSpace V K]
    [LieGroup 𝓘(ℝ,V) ∞ K] [CompactSpace K]
    (hi : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,B) ∞ K.subtype)
    (hsplit : Function.Bijective (fun z : V × V =>
      differential V B K.subtype z.1 + Complex.I • differential V B K.subtype z.2)) :
    SimplyConnectedSpace (G ⧸ K) ∧ ∃ (W : Submodule ℝ B) (a : ChartedSpace W (G ⧸ K)),
      letI := a
      ∃ hman : IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K),
      letI := hman
      ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K) ∧
      SmoothQuotientSections B K W ∧
      ∃ h, IsSmoothRiemannianMetric W h ∧
        (∀ (b : G) (r : G ⧸ K) (v w : W),
          h (b • r) (chartDifferential W W (fun p : G ⧸ K => b • p) r v)
            (chartDifferential W W (fun p : G ⧸ K => b • p) r w) = h r v w) ∧
        Hadamard.GeodesicallyComplete h ∧ Hadamard.NPC h ∧
        ∀ (u : ℕ → X × ℝ → G ⧸ K) (e q : ℕ → X × ℝ → ℝ),
        (∀ j, MetricHeatFlow g h (u j) (e j) (q j)) →
        (∀ U : Set X, IsOpen U → IsCompact (closure U) → ∀ j,
          IntegrableOn (e j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume) ∧
          IntegrableOn (q j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume)) →
        (∀ U : Set X, IsOpen U → IsCompact (closure U) →
          ∃ C : ℝ, ∀ j, localIntegral σ U (e j) ≤ C) →
        (∀ U : Set X, IsOpen U → IsCompact (closure U) →
          Tendsto (fun j => localIntegral σ U (q j)) atTop (𝓝 0)) →
        ∀ A : Set X, A.Nonempty → IsCompact A →
        let n := fun (j : ℕ) (x : X) => metricSliceNorms hg h (fun y => u j (y,0)) x
        (∃ C : ℝ, ∀ j x, x ∈ A → (n j x).1 ≤ C) ∧
        (∀ j, BddAbove (Set.range fun x : A => (n j x).2)) ∧
        BddAbove (Set.range fun j => ⨆ x : A, (n j x).1) ∧
          Tendsto (fun j => ⨆ x : A, (n j x).2) atTop (𝓝 0) := by
  have : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  obtain ⟨hsc,W,a,hm,hπ,hs,h,hr,hinv,hc,hn⟩ := invariantHadamardQuotient V hG K hi hsplit
  exact ⟨hsc,W,a,hm,hπ,hs,h,hr,hinv,hc,hn,heatSlices_of_NPC hg hσ hn⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
