import ComplexFiberBundle.Geometry.Mabuchi.BBReferenceSmooth
import ComplexFiberBundle.Geometry.Mabuchi.BBEntropy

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

variable {P A : Forms n Y}

/-- Against an arbitrary metric the Laplacian of the fixed logarithmic
volume ratio is a difference of the two fixed Ricci traces. -/
theorem lap_fixed_logRatio (hΩ : Kahler Ω) (hP : Kahler P) (hA : Kahler A) (y : Y) :
    lap A (fun z => Real.log (volumeRatio Ω P z)) y =
      KEnergy.ricciTrace Ω A y - KEnergy.ricciTrace P A y := by
  have hf := smoothSlice (smooth_logRatio hΩ (fun _ => hP) (Aubin.regular_const hP))
    (t := 0) univ_mem
  obtain ⟨c,x,hx,rfl⟩ := patch_cover (n:=n) y
  have hg : SmoothPotential (n:=n) (fun z => Real.log (volumeRatio Ω P z)) := hf
  rw [lap_chart hA hg c hx,KEnergy.ricci_in_chart hΩ hA c hx,
    KEnergy.ricci_in_chart hP hA c hx,curv_logRatio hΩ hP c hx,KEnergy.trace_apply_sub]
  ring

/-- Adding the entropy supporting functional changes the reference
curvature in the slope to that of the supporting metric. -/
theorem b_add_support_deriv (hΩ : Kahler Ω) (hP : Kahler P)
    (hU : SmoothAlong (n := n) univ U)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Aubin.Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b)
    (r t : ℝ) :
    deriv (entropySupport Ω P ρ) t + b Ω ρ U r t =
      ∫ y, (r - KEnergy.ricciTrace P (ρ t) y) * timePotential U t y ∂volumeOf (ρ t) := by
  have hv := (smoothTime hU (t := t) univ_mem).1
  have h₁ := KEnergy.ricci_continuous hΩ (hρ t)
  have h₂ := KEnergy.ricci_continuous hP (hρ t)
  have hi : Integrable (fun y => timePotential U t y *
      (KEnergy.ricciTrace Ω (ρ t) y - KEnergy.ricciTrace P (ρ t) y)) (volumeOf (ρ t)) :=
    KEnergy.integrable_volume (hρ t) (hv.mul (h₁.sub h₂))
  have hj : Integrable (fun y => (r - KEnergy.ricciTrace Ω (ρ t) y) * timePotential U t y)
      (volumeOf (ρ t)) := KEnergy.integrable_volume (hρ t) ((continuous_const.sub h₁).mul hv)
  rw [(entropySupport_deriv hΩ hP hU hρ hr he t).deriv,b_eq hΩ hU hρ hr]
  simp_rw [lap_fixed_logRatio hΩ hP (hρ t)]
  rw [← integral_add hi hj]
  apply integral_congr_ae
  filter_upwards with y
  ring

end ComplexFiberBundle.Geometry.Mabuchi.BB
end