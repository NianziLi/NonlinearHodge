import ComplexFiberBundle.Geometry.Mabuchi.OrbitVolumeRatio
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKVariationDual

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives

namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A : Forms n Y}

/-- The logarithm of the intrinsic volume quotient is the difference
of logarithmic densities in every complex coordinate patch. -/
theorem logRatio_chart (hΩ : Kahler Ω) (hA : Kahler A)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    Real.log (volumeRatio Ω A (c.param z)) = logDens (A c) z - logDens (Ω c) z := by
  rw [volumeRatio_chart hΩ hA c hz,PotentialEstimate.coeff_eq_density hA c hz,
    PotentialEstimate.coeff_eq_density hΩ c hz]
  exact Real.log_div (localDensity_pos _ (((hA.1 c).2.2 z hz).2.2.1)).ne'
    (localDensity_pos _ (((hΩ.1 c).2.2 z hz).2.2.1)).ne'

/-- The complex Hessian of the volume quotient logarithm equals the
difference of the two logarithmic density Hessians. -/
theorem curv_logRatio (hΩ : Kahler Ω) (hA : Kahler A)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    curv ((fun y => Real.log (volumeRatio Ω A y)) ∘ c.param) z =
      curv (logDens (A c)) z - curv (logDens (Ω c)) z := by
  let f := (fun y => Real.log (volumeRatio Ω A y)) ∘ c.param
  have he : f =ᶠ[𝓝 z] logDens (A c) - logDens (Ω c) := by
    filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact logRatio_chart hΩ hA c hw
  have hd : fderiv ℝ f =ᶠ[𝓝 z] fderiv ℝ (logDens (A c)) - fderiv ℝ (logDens (Ω c)) := by
    filter_upwards [he.eventuallyEq_nhds,c.openDom.mem_nhds hz] with w hw hw'
    exact hw.fderiv_eq.trans (fderiv_sub
      ((density_log_smooth hA c hw').differentiableAt (by simp))
      ((density_log_smooth hΩ c hw').differentiableAt (by simp)))
  have hs (B : Forms n Y) (hB : Kahler B) : DifferentiableAt ℝ (fderiv ℝ (logDens (B c))) z := by
    have hs' : ContDiffAt ℝ ∞ (fderiv ℝ (logDens (B c))) z :=
      (density_log_smooth hB c hz).fderiv_right (by simp)
    exact hs'.differentiableAt (by simp)
  have hh : fderiv ℝ (fderiv ℝ f) z =
      fderiv ℝ (fderiv ℝ (logDens (A c))) z - fderiv ℝ (fderiv ℝ (logDens (Ω c))) z :=
    hd.fderiv_eq.trans (fderiv_sub (hs A hA) (hs Ω hΩ))
  change curv f z = _
  ext v w
  simp only [curv_apply,sub_apply,hh]
  ring

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
