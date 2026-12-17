import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedProductLifts
import ComplexFiberBundle.Geometry.KahlerFibrations.PrincipalAxes

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι κ : Type*} {X : ComplexManifold.{0}}
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A fiberwise holomorphic logarithmic first variation, expressed in all
source and target frames. No smooth family of multipliers is specified. -/
def HasLiftVariation (H : TotalLineAtlas X κ) (L : LineAtlas n Y ι)
    (j : B → Y → X.carrier) (s u : B) : Prop :=
  ∃ b : ι → κ → Y → ℂ,
    (∀ i k y, y ∈ L.U i → j s y ∈ H.U k →
      MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,ℂ) (b i k) y) ∧
    ∀ i k i' k' y, y ∈ L.U i → j s y ∈ H.U k →
      y ∈ L.U i' → j s y ∈ H.U k' →
      b i' k' y - b i k y =
        tangentD ℝ B ℂ (fun t => H.τ k k' (j t y)) s u / H.τ k k' (j s y)

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
