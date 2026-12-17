import ComplexFiberBundle.Geometry.Mabuchi.BBReferenceSmooth
import ComplexFiberBundle.Geometry.Mabuchi.BBGreen

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open Equivariant HolomorphicVariation Orbit Delta
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

/-- First variation of the reference part of the Mabuchi slope
on a smooth path. No equation on the acceleration is required. -/
theorem b_deriv (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (r t : ℝ) :
    HasDerivAt (b Ω ρ U r) (∫ y, reference Ω ρ U r t y ∂volumeOf (ρ t)) t := by
  obtain ⟨G⟩ := RealGradient.exists_grad (hρ t) (smoothTime hU (t := t) univ_mem)
  have hf := smooth_logRatio hΩ hρ hr
  rw [reference_integral hΩ hU hρ hr he r t G,integral_L hU hρ hr hf t]
  apply ((KEnergy.second_deriv hΩ hU hρ hr he (smooth_time hU) t r G G).sub
    (integral_deriv hΩ hU hρ hr he (smooth_D hU hρ hr hf) t)).congr_of_eventuallyEq
  exact Eventually.of_forall (b_split hΩ hU hρ hr he r)

theorem b_contDiff (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (r : ℝ) : ContDiff ℝ 1 (b Ω ρ U r) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun t => (b_deriv hΩ hU hρ hr he r t).differentiableAt,?_⟩
  exact (reference_integral_continuous hΩ hU hρ hr he r).congr
    (fun t => (b_deriv hΩ hU hρ hr he r t).deriv.symm)

theorem b_increment (hΩ : Kahler Ω) (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (r s t : ℝ) :
    b Ω ρ U r t - b Ω ρ U r s =
      ∫ z in s..t, ∫ y, reference Ω ρ U r z y ∂volumeOf (ρ z) := by
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => b_deriv hΩ hU hρ hr he r z)
    ((reference_integral_continuous hΩ hU hρ hr he r).intervalIntegrable s t)).symm

end ComplexFiberBundle.Geometry.Mabuchi.BB
end