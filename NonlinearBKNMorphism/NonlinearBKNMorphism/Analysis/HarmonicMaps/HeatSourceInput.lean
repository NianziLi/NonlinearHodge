import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatBoundedRestart
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPatchJetCutoff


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

variable (L : Γ → Y → Y) (C : GeodesicallyComplete m) (T : ℝ)
    (u : Fin P.count → (ℝ × E) →ᵇ F)

def potential (i : Fin P.count) (z : E × ℝ) : F :=
  volterra (frozen (A.A i)) T (u i) (z.2,z.1)

def residual (i : Fin P.count) (z : E × ℝ) : F :=
  volterra (defect e (A.A i) (A.b i)) T (u i) (z.2,z.1)

def SourceEquation (b : Fin P.count → E → F) : Prop :=
  CoupledSourceEquation e A.A A.b (P.jetBlock L g A.frame)
    (fun i j => (P.patch i).shift (P.patch j))
    (P.incrementSource g A.frame C b) T u

omit [IsManifold 𝓘(ℝ,E) ∞ S] [T2Space Y] in
lemma SourceEquation.apply {b : Fin P.count → E → F}
    (h : A.SourceEquation L C T u b) (i : Fin P.count) (x : E) (t : ℝ) :
    u i (t,x) = P.localSource g A.frame C i x
      (P.rebuildJet L g A.frame (A.potential T u) (A.residual T u) i x t +
        P.backgroundJet g A.frame b i x) :=
  h i t x

omit [IsManifold 𝓘(ℝ,E) ∞ S] [T2Space Y] in
lemma SourceEquation.cutoff {b : Fin P.count → E → F}
    (h : A.SourceEquation L C T u b) (η : Fin P.count → E → ℝ)
    (hη : ∀ i x, x ∈ ball (P.patch i).center (2*(P.patch i).r) → η i x = 1) :
    CoupledSourceEquation e A.A A.b
      (fun i j x => η i x • P.jetBlock L g A.frame i j x)
      (fun i j => (P.patch i).shift (P.patch j))
      (P.incrementSource g A.frame C b) T u := by
  intro i t x
  rw [h i t x]
  by_cases hx : x ∈ ball (P.patch i).center (2*(P.patch i).r)
  · simp only [hη i x hx,one_smul]
  · rw [P.incrementSource_support g A.frame C b i x hx,P.incrementSource_support g A.frame C b i x hx]

end HeatCover.FrameSystem

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
