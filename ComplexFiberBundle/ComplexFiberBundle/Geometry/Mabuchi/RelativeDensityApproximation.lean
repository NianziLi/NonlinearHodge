import ComplexFiberBundle.Geometry.Mabuchi.LichnerowiczDensity
import ComplexFiberBundle.Geometry.Mabuchi.WeakLichnerowiczRegularity

/-!
# Lichnerowicz range approximation for relative volume

The moments of two volumes agree on real holomorphic gradient potentials.
Their relative density minus one can therefore be approximated in L¹
by the Lichnerowicz images of smooth real scalars.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y] {om : Forms n Y} (ho : Kahler om)

theorem lichnerowicz_approximation
    {f : Y → ℝ} (hf : Continuous f)
    (h : ∀ v : Scalar n Y, (∀ c, ContDiffOn ℂ ∞ ((RealGradient.gradOf ho v).W c) c.dom) →
      (∫ y, f y * v.val y ∂kahlerVolume om) = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Scalar n Y, (∫ y, |f y - (RealGradient.lich ho v).val y| ∂kahlerVolume om) < ε := by
  exact approximation_of_regular_kernel ho (fun {_} hu {_} hC hw =>
    smooth_of_weakKernel ho hu hC hw) hf h ε hε

theorem relative_density_approximation
    (μ : Measure Y) (d : Y → ℝ) (hd : Continuous d)
    (den : ∀ v : Y → ℝ, Continuous v → (∫ y, v y ∂μ) = ∫ y, d y * v y ∂kahlerVolume om)
    (h : ∀ v : Scalar n Y, (∀ c, ContDiffOn ℂ ∞ ((RealGradient.gradOf ho v).W c) c.dom) →
      (∫ y, v.val y ∂μ) = ∫ y, v.val y ∂kahlerVolume om)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : Scalar n Y, (∫ y, |d y - 1 - (RealGradient.lich ho u).val y| ∂kahlerVolume om) < ε :=
  lichnerowicz_approximation ho (f := fun y => d y - 1) (hd.sub (continuous_const (y := (1 : ℝ)))) (density_moments ho μ d hd den h) ε hε

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich
end
