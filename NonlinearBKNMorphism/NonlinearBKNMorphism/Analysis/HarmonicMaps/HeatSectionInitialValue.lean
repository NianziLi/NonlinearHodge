import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalEvolution
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatReconstructionContinuity
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatLocalSourceSystem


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


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space Y]
    [IsManifold 𝓘(ℝ,E) ∞ D] [IsManifold 𝓘(ℝ,E) ∞ S]
    {g : D → Bil E} {T : ℝ} {U₀ : D → Y}

namespace HeatCover

/-- A local solution in the pullback bundle gives a metric heat flow
continuous up to its initial map. Regularity in time is needed only
in the open interval. -/
theorem localEvolution_of_sections (P : HeatCover E F π f)
    (C : GeodesicallyComplete m) (hn : NPC m) (H : HeatDeck (E:=E) π f m L)
    (hg : IsSmoothRiemannianMetric E g) (hm : IsSmoothRiemannianMetric F m)
    (hd : ∀ γ : Γ, HeatIsometry g (fun d => γ • d))
    (he₀ : ∀ γ d, U₀ (γ • d) = L γ (U₀ d))
    (b : Fin P.count → E → F)
    (hb : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      ContinuousAt (b i) x)
    (hb₀ : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) →
      U₀ ((P.patch i).lift x) =
        heatCoordinates C f (P.patch i).p (P.patch i).y (x,b i x))
    (w : Fin P.count → E × ℝ → F)
    (hw : ∀ i, Continuous (w i)) (hw₀ : ∀ i x, w i (x,0) = 0)
    (hv : P.Coherent L (P.restartedSection L b w) (Ioo 0 T))
    (hs : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ Ioo 0 T →
      ContDiffAt ℝ ∞ (P.restartedSection L b w i) (x,t))
    (hp : ∀ i x t, x ∈ ball (P.patch i).center (2*(P.patch i).r) → t ∈ Ioo 0 T →
      ∃ c : E → Fin (Module.finrank ℝ E) → E,
        SpatialFrame (metricInChart g (P.patch i).p) x (c x) ∧
        frameEquation C g f (P.patch i).p (P.patch i).y c (P.restartedSection L b w i) x t) :
    LocalEvolution π L g m U₀ T := by
  let : ContinuousConstSMul Γ D := ⟨fun γ => (hd γ).smooth.continuous⟩
  obtain ⟨U,e,q,hu,he,he',hq,hr⟩ := P.metricFlowOfSections C hn H hg hm hd
    isOpen_Ioo hv hs hp
  refine ⟨U,e,q,hu,he,he',hq,?_⟩
  refine P.reconstruction_continuous C hn H (fun γ => (hd γ).smooth) he₀ he ?_ ?_ hr
  · rintro i ⟨x,t⟩ ⟨hx,-⟩
    exact (((hb i x hx).comp (x:=(x,t)) (f:=Prod.fst) continuousAt_fst).add
      (P.localSum_continuous H hx hw)).continuousWithinAt
  · intro i x hx
    simpa only [restartedSection,localSum,hw₀,map_zero,Finset.sum_const_zero,add_zero]
      using hb₀ i x hx

end HeatCover

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
