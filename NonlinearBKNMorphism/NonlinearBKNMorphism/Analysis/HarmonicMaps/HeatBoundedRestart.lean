import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatFrameSource
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRestartLogBound


noncomputable section
open Filter Set
open scoped Topology ContDiff Manifold
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

open CompactRealFormMetricDescent Hadamard Hadamard.GeodesicallyComplete Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open Metric
variable {S D Y : Type*} [TopologicalSpace S] [TopologicalSpace D] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace E S] [ChartedSpace E D]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
  {Γ : Type*} [Group Γ] [MulAction Γ D]
  {π : D → S} {f : D → Y} {m : Y → Bil F} {L : Γ → Y → Y}

open scoped BoundedContinuousFunction
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,E) ∞ S]
  [MeasurableSpace E] [BorelSpace E] [T2Space Y]

namespace HeatCover.FrameSystem

variable {P : HeatCover E F π f} {g : D → Bil E}
  {e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
  (A : P.FrameSystem g e)

variable [SimplyConnectedSpace Y] [ContinuousConstSMul Γ D]


/-- A uniform short-time source on every previous solution slice with
bounded energy and speed densities and bounded distance to f. All
spatial coefficients, chart radii and the reference f stay fixed. -/
theorem source_restartBound (C : GeodesicallyComplete m) (hn : NPC m)
    (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (R : ℝ) :
    ∃ T₀ M K : ℝ, 0 < T₀ ∧ T₀ ≤ 1 ∧ 0 < M ∧ 0 ≤ K ∧
      ∀ T, 0 < T → T ≤ T₀ →
      ∀ (I : Set ℝ) (U : D × ℝ → Y) (a q : S × ℝ → ℝ),
      IsOpen I →
      MetricHeatFlowOn g m U (fun z => a (π z.1,z.2)) (fun z => q (π z.1,z.2)) I →
      ∀ s ∈ I, (∀ y, a (y,s) ≤ R ∧ q (y,s) ≤ R) →
      (∀ d, distance m (U (d,s)) (f d) ≤ R) →
      A.HasSource L (P.incrementSource g A.frame C (P.restartSlice C hn U s)) T M K := by
  obtain ⟨M,hM,hB⟩ := P.restartCoordinates_bound C hn H hg hm R
  obtain ⟨T₀,K,h₀,h₁,hK,h⟩ := A.source_restart H hg C hn hm hM
  refine ⟨T₀,2*M+1,K,h₀,h₁,by positivity,hK,?_⟩
  intro T hT ht I U a q ho hu s hs ha hd
  refine h T hT ht I U _ _ ho hu s hs ?_
  intro i x hx
  exact hB I U a q ho hu s hs ha hd i x (ball_subset_closedBall
    (ball_subset_ball (by linarith [(P.patch i).hr]) hx))

end HeatCover.FrameSystem

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
