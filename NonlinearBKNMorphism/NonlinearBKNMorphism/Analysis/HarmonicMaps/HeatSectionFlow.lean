import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPatchReconstruction
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLiftedEquation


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

namespace HeatCover

variable [IsManifold 𝓘(ℝ,E) ∞ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space Y]
  (P : HeatCover E F π f) {I : Set ℝ} {v : Fin P.count → E × ℝ → F}

/-- On each lifted patch solve the semilinear section equation in
orthonormal spatial frames. Agreement by the linear pullback bundle
transitions then gives a single equivariant metric heat flow, including
both nonnegative densities on the quotient. -/
theorem metricFlowOfSections (C : GeodesicallyComplete m) (hn : NPC m)
    (H : HeatDeck (E:=E) π f m L) {g : D → Bil E}
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    (ho : IsOpen I)
    (hv : P.Coherent L v I)
    (hs : ∀ (i : Fin P.count) (x : E) (t : ℝ),
      x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I → ContDiffAt ℝ ∞ (v i) (x,t))
    (hp : ∀ (i : Fin P.count) (x : E) (t : ℝ),
      x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I →
      ∃ c : E → Fin (Module.finrank ℝ E) → E,
        SpatialFrame (metricInChart g (P.patch i).p) x (c x) ∧
        frameEquation C g f (P.patch i).p (P.patch i).y c (v i) x t) :
    ∃ (u : D × ℝ → Y) (e q : S × ℝ → ℝ),
      MetricHeatFlowOn g m u (fun z => e (π z.1,z.2)) (fun z => q (π z.1,z.2)) I ∧
      (∀ (γ : Γ) d t, t ∈ I → u (γ • d,t) = L γ (u (d,t))) ∧
      (∀ z, 0 ≤ e z) ∧ (∀ z, 0 ≤ q z) ∧
      ∀ (i : Fin P.count) (x : E) (t : ℝ),
        x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ I →
        u ((P.patch i).lift x,t) =
          heatCoordinates C f (P.patch i).p (P.patch i).y (x,v i (x,t)) := by
  obtain ⟨u,hu,he,hl,ht⟩ := P.reconstruct C hn H g hm ho (fun γ => (hd γ).smooth) hv hs hp
  have hπ : ∀ a b : D, π b = π a → ∃ γ : Γ, γ • a = b :=
    fun a b hab => (H.transitive a b hab).exists
  have h := P.liftedEquation_of_isometry L hπ hg hd hm H.action ho hu he ht
  obtain ⟨e,q,hf,h₁,h₂⟩ := descendedHeatFlowOn π L hg hm hπ
    (fun γ => (hd γ).smooth) (fun γ => (hd γ).metric)
    (fun γ => (H.action γ).smooth) (fun γ => (H.action γ).metric) ho hu he h
  exact ⟨u,e,q,hf,he,h₁,h₂,hl⟩

end HeatCover

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
