import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSectionFlow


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

variable [IsManifold 𝓘(ℝ,E) ∞ D] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space Y]


namespace HeatPatch

variable (P : HeatPatch E F π f) (C : GeodesicallyComplete m) (g : D → Bil E)
  (c : E → Fin (Module.finrank ℝ E) → E) (v : E × ℝ → F) (x : E) (t : ℝ)

/-- Defect of the local heat equation in the frame along f. -/
def frameError : F :=
  deriv (fun s => v (x,s)) t -
    (∑ i, fderiv ℝ (fderiv ℝ (fun r => v (r,t))) x (c x i) (c x i)) -
    frameReaction C g f P.p P.y c x (v (x,t)) (fderiv ℝ (fun r => v (r,t)) x)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space Y] in
theorem frameError_eq_zero_iff (hv : DifferentiableAt ℝ (fun s => v (x,s)) t) :
    P.frameError C g c v x t = 0 ↔ frameEquation C g f P.p P.y c v x t := by
  unfold frameError frameEquation
  rw [sub_eq_zero]
  constructor
  · intro h
    exact hv.hasDerivAt.congr_deriv (sub_eq_iff_eq_add'.mp h)
  · intro h
    exact sub_eq_iff_eq_add'.mpr h.deriv

end HeatPatch

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
