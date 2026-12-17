import ComplexFiberBundle.Geometry.Mabuchi.BBReferencePartition
import ComplexFiberBundle.Geometry.Mabuchi.BBFlux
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

variable {ι : Type} [Fintype ι] {η ℓ : ι → Y → ℝ} {χ : ℝ → ℝ}

/-- Assemble the space-time Green identities without differentiating
the continuous weight. The scalar coefficient is unrestricted. -/
theorem flux_assembly {H : ℝ → Y → ℝ}
    (hp : PotentialPath Ω ρ U) (hχ : TimeTest χ)
    (hη : ∀ i, SmoothPotential (n := n) (η i))
    (hs : ∀ y, ∑ i, η i y = 1)
    (hℓ : ∀ i, SmoothPotential (n := n) (ℓ i))
    (hlocal : ∀ i (t : ℝ), ∀ y, η i y ≠ 0 →
      L ρ U (fun _ => ℓ i) t y = reference Ω ρ U 0 t y)
    (hH : Continuous (fun p : ℝ × Y => H p.1 p.2)) (r : ℝ) :
    (∑ i, flux ρ U χ (η i) (fun t y => H t y + ℓ i y)) =
      (∫ t in (0:ℝ)..1, deriv (deriv χ) t * ∫ y, H t y ∂volumeOf (ρ t)) +
        deriv χ 0 * (∫ y, H 0 y ∂volumeOf (ρ 0)) -
        deriv χ 1 * (∫ y, H 1 y ∂volumeOf (ρ 1)) -
        (∫ t in (0:ℝ)..1, deriv χ t * b Ω ρ U r t) -
        r * (∫ t in (0:ℝ)..1, χ t * ∫ y, acceleration ρ U t y ∂volumeOf (ρ t)) := by
  simp_rw [fun i => flux_offset hp hχ (hη i) (hℓ i) hH]
  rw [Finset.sum_add_distrib,flux_partition hp hχ hη hs hH,offset_partition hp hχ hη hs hlocal r]
  ring

/-- Truncating the logarithmic entropy density at an affine function
of the potential makes a continuous weight for the assembled identity. -/
theorem cut_assembly (hp : PotentialPath Ω ρ U) (hχ : TimeTest χ)
    (hη : ∀ i, SmoothPotential (n := n) (η i))
    (hs : ∀ y, ∑ i, η i y = 1)
    (hℓ : ∀ i, SmoothPotential (n := n) (ℓ i))
    (hlocal : ∀ i (t : ℝ), ∀ y, η i y ≠ 0 →
      L ρ U (fun _ => ℓ i) t y = reference Ω ρ U 0 t y)
    (A C r : ℝ) :
    (∑ i, flux ρ U χ (η i) (fun t y => max (logRatio Ω ρ t y) (-A - C * U t y) + ℓ i y)) =
      (∫ t in (0:ℝ)..1, deriv (deriv χ) t * cutEntropy Ω ρ U A C t) +
        deriv χ 0 * cutEntropy Ω ρ U A C 0 - deriv χ 1 * cutEntropy Ω ρ U A C 1 -
        (∫ t in (0:ℝ)..1, deriv χ t * b Ω ρ U r t) -
        r * (∫ t in (0:ℝ)..1, χ t * ∫ y, acceleration ρ U t y ∂volumeOf (ρ t)) := by
  have hc := continuous_joint (smooth_logRatio hp.base hp.positive hp.regular)
  have hH : Continuous (fun p : ℝ × Y =>
      max (logRatio Ω ρ p.1 p.2) (-A - C * U p.1 p.2)) :=
    hc.max (continuous_const.sub (continuous_const.mul (continuous_joint hp.smooth)))
  exact flux_assembly (H := fun t y => max (logRatio Ω ρ t y) (-A - C * U t y))
    hp hχ hη hs hℓ hlocal hH r

theorem cut_assembly_zero (hp : PotentialPath Ω ρ U) (hχ : TimeTest χ)
    (hη : ∀ i, SmoothPotential (n := n) (η i))
    (hs : ∀ y, ∑ i, η i y = 1)
    (hℓ : ∀ i, SmoothPotential (n := n) (ℓ i))
    (hlocal : ∀ i (t : ℝ), ∀ y, η i y ≠ 0 →
      L ρ U (fun _ => ℓ i) t y = reference Ω ρ U 0 t y)
    (A C : ℝ) :
    (∑ i, flux ρ U χ (η i) (fun t y => max (logRatio Ω ρ t y) (-A - C * U t y) + ℓ i y)) =
      (∫ t in (0:ℝ)..1, deriv (deriv χ) t * cutEntropy Ω ρ U A C t) +
        deriv χ 0 * cutEntropy Ω ρ U A C 0 - deriv χ 1 * cutEntropy Ω ρ U A C 1 -
        (∫ t in (0:ℝ)..1, deriv χ t * b Ω ρ U 0 t) := by
  simpa only [zero_mul,sub_zero] using cut_assembly hp hχ hη hs hℓ hlocal A C 0

end ComplexFiberBundle.Geometry.Mabuchi.BB
end