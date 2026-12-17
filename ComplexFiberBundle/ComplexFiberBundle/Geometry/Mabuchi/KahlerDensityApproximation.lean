import ComplexFiberBundle.Geometry.Mabuchi.RelativeDensityApproximation
import ComplexFiberBundle.Geometry.Mabuchi.OrbitVolumeRatio
import ComplexFiberBundle.Geometry.Mabuchi.PotentialVolume
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration
import Batteries.Tactic.OpenPrivate

/-!
# Pointwise volume ratio and approximation at a critical orbit

All continuous densities for two smooth Kähler volumes coincide with
their quotient of chart coefficients. The critical point condition on
the orbit therefore gives an approximation for this same chart ratio.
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


open GeodesicTrace Equivariant VolumeComparison OrbitMinimum
open private family_ratio family_ratio_chart family_volume_transport
  from ComplexFiberBundle.Geometry.Mabuchi.MabuchiFiberIntegration
open private poissonContinuous_zero from
  ComplexFiberBundle.Geometry.Mabuchi.WeakPoissonForDivergence

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y] {om η : Forms n Y} (ho : Kahler om) (hη : Kahler η)

include ho hη in
theorem kahler_density_chart {d : Y → ℝ}
    (hd : RelativeDensity (kahlerVolume om) (kahlerVolume η) d)
    (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
    d (c.param x) = symplecticDensity (η c x) / symplecticDensity (om c x) := by
  have eq (p : Patch n Y) (z : Coord n) (hz : z ∈ p.dom) :
      family_ratio om η (p.param z) =
        symplecticDensity (η p z) / symplecticDensity (om p z) := by
    rw [family_ratio_chart hη ho p hz, PotentialEstimate.coeff_eq_density hη p hz,
      PotentialEstimate.coeff_eq_density ho p hz]
  have hs : SmoothPotential (n := n) (family_ratio om η) := by
    apply PotentialConnection.smoothFromPatches
    intro p z hz
    apply ((smooth_density_at hη p hz).div (smooth_density_at ho p hz)
      (density_pos_at ho p hz).ne').congr_of_eventuallyEq
    filter_upwards [p.openDom.mem_nhds hz] with t ht
    exact eq p t ht
  let r := family_ratio om η
  let f := d - r
  have hf : Continuous f := hd.1.sub hs.1
  have hv := family_volume_transport hη ho (f := f) (g := fun y => r y * f y) hf
    (hs.1.mul hf) (fun _ => rfl)
  rw [dV_eq_kahlerVolume hη,dV_eq_kahlerVolume ho,hd.2 f hf] at hv
  have hz : (∫ y, f y * f y ∂kahlerVolume om) = 0 := by
    have e (y : Y) : f y * f y = d y * f y - r y * f y := sub_mul _ _ _
    simp_rw [e]
    exact (integral_sub (poissonIntegrable ho (hd.1.mul hf))
      (poissonIntegrable ho (hs.1.mul hf))).trans (sub_eq_zero.mpr hv)
  have h0 := poissonContinuous_zero ho (f := fun y => f y * f y)
    (hf.mul hf) (fun _ => mul_self_nonneg _) hz
  exact (sub_eq_zero.mp (mul_self_eq_zero.mp (h0 (c.param x)))).trans (eq c x hx)

include ho hη in
theorem kahler_density_approximation
    (h : ∀ (v : Scalar n Y) (Z : Patch n Y → Coord n → Coord n),
      (∀ c, ∀ z ∈ c.dom, ∀ a, om c z (Z c z) (Complex.I • a) =
        fderiv ℝ (v.val ∘ c.param) z a) →
      (∀ p, ContDiffOn ℂ ∞ (Z p) p.dom) →
      (∫ y, v.val y ∂kahlerVolume η) = ∫ y, v.val y ∂kahlerVolume om) :
    ∃ d : Y → ℝ, SmoothPotential (n := n) d ∧ (∀ y, 0 < d y) ∧
      RelativeDensity (kahlerVolume om) (kahlerVolume η) d ∧
      (∀ c : Patch n Y, ∀ x ∈ c.dom, d (c.param x) =
        symplecticDensity (η c x) / symplecticDensity (om c x)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ u : Scalar n Y,
        (∫ y, |d y - 1 - (RealGradient.lich ho u).val y| ∂kahlerVolume om) < ε := by
  obtain ⟨d,hs,hpos,hd⟩ := kahler_density ho hη
  refine ⟨d,hs,hpos,hd,kahler_density_chart ho hη hd,
    relative_density_approximation ho (kahlerVolume η) d hd.1 hd.2 ?_⟩
  intro v hv
  exact h v (RealGradient.gradOf ho v).W (RealGradient.gradOf ho v).grad hv

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich
end
