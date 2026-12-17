import ComplexFiberBundle.Geometry.Mabuchi.BBReference
import ComplexFiberBundle.Geometry.Mabuchi.BBTestRegular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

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

private lemma a_cont (hp : PotentialPath Ω ρ U) :
    Continuous (fun t => ∫ y, acceleration ρ U t y ∂volumeOf (ρ t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (integral_deriv hp.base hp.smooth hp.positive hp.regular hp.equation
      (smooth_D hp.smooth hp.positive hp.regular (smooth_time hp.smooth)) t).continuousAt

private lemma reference_zero (hp : PotentialPath Ω ρ U) (r t : ℝ) :
    (∫ y, reference Ω ρ U 0 t y ∂volumeOf (ρ t)) =
      (∫ y, reference Ω ρ U r t y ∂volumeOf (ρ t)) -
      r * ∫ y, acceleration ρ U t y ∂volumeOf (ρ t) := by
  have ha := smooth_D hp.smooth hp.positive hp.regular (smooth_time hp.smooth)
  have hs := reference_smooth hp.base hp.smooth hp.positive hp.regular hp.equation r
  have hi := KEnergy.integrable_volume (hp.positive t) (smoothSlice hs (t:=t) univ_mem).1
  have hj : Integrable (fun y => r * acceleration ρ U t y) (volumeOf (ρ t)) :=
    KEnergy.integrable_volume (hp.positive t)
      (continuous_const.mul (smoothSlice ha (t:=t) univ_mem).1)
  rw [← integral_const_mul,← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with y
  obtain ⟨c,x,hx,rfl⟩ := patch_cover (n:=n) y
  rw [reference_chart hp.base hp.smooth hp.positive hp.regular hp.equation 0 t c x hx,
    reference_chart hp.base hp.smooth hp.positive hp.regular hp.equation r t c x hx]
  unfold referenceIn
  dsimp only
  ring

/-- The scalar coefficient contributes exactly the integrated acceleration. -/
theorem reference_by_parts (hp : PotentialPath Ω ρ U) (hχ : TimeTest χ) (r : ℝ) :
    (∫ t in (0:ℝ)..1, χ t * ∫ y, reference Ω ρ U 0 t y ∂volumeOf (ρ t)) =
      -(∫ t in (0:ℝ)..1, deriv χ t * b Ω ρ U r t) -
      r * (∫ t in (0:ℝ)..1, χ t * ∫ y, acceleration ρ U t y ∂volumeOf (ρ t)) := by
  have hc := reference_integral_continuous hp.base hp.smooth hp.positive hp.regular hp.equation r
  have hb := b_continuous hp.base hp.smooth hp.positive hp.regular r
  have hd := b_deriv hp.base hp.smooth hp.positive hp.regular hp.equation r
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) hχ.smooth.continuous.continuousOn hb.continuousOn
    (fun t _ => (hχ.smooth.differentiable (by simp) t).hasDerivAt)
    (fun t _ => hd t) ((hχ.smooth.continuous_deriv (by simp)).intervalIntegrable 0 1)
    (hc.intervalIntegrable 0 1)
  rw [hχ.right,hχ.left,zero_mul,zero_mul,sub_zero,zero_sub] at hh
  have hi : IntervalIntegrable
      (fun t => χ t * ∫ y, reference Ω ρ U r t y ∂volumeOf (ρ t)) volume 0 1 :=
    (hχ.smooth.continuous.mul hc).intervalIntegrable 0 1
  have hj : IntervalIntegrable
      (fun t => r * (χ t * ∫ y, acceleration ρ U t y ∂volumeOf (ρ t))) volume 0 1 :=
    (continuous_const.mul (hχ.smooth.continuous.mul (a_cont hp))).intervalIntegrable 0 1
  rw [← hh,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub hi hj]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [reference_zero hp r t]
  ring

/-- A local equality on the nonzero locus of each weight suffices,
including when the local potentials have unrelated global extensions. -/
theorem offset_partition (hp : PotentialPath Ω ρ U) (hχ : TimeTest χ)
    (hη : ∀ i, SmoothPotential (n := n) (η i))
    (hs : ∀ y, ∑ i, η i y = 1)
    (hlocal : ∀ i (t : ℝ), ∀ y, η i y ≠ 0 →
      L ρ U (fun _ => ℓ i) t y = reference Ω ρ U 0 t y)
    (r : ℝ) :
    (∑ i, ∫ t in (0:ℝ)..1, χ t * ∫ y,
      η i y * L ρ U (fun _ => ℓ i) t y ∂volumeOf (ρ t)) =
      -(∫ t in (0:ℝ)..1, deriv χ t * b Ω ρ U r t) -
      r * (∫ t in (0:ℝ)..1, χ t * ∫ y, acceleration ρ U t y ∂volumeOf (ρ t)) := by
  let R := reference Ω ρ U 0
  let f := fun i t y => η i y * R t y
  have he (i t y) : η i y * L ρ U (fun _ => ℓ i) t y = f i t y := by
    by_cases hv : η i y = 0
    · simp only [hv,f,zero_mul]
    · exact congrArg (η i y * ·) (hlocal i t y hv)
  have hsR := reference_smooth hp.base hp.smooth hp.positive hp.regular hp.equation 0
  have hf (i : ι) : SmoothAlong (n := n) univ (f i) :=
    fun c => (Aubin.along_const (hη i) c).mul (hsR c)
  have hc (i : ι) : Continuous (fun t => ∫ y, f i t y ∂volumeOf (ρ t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (integral_deriv hp.base hp.smooth hp.positive hp.regular hp.equation (hf i) t).continuousAt
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun t => χ t * ∫ y, f i t y ∂volumeOf (ρ t)) volume 0 1 :=
    (hχ.smooth.continuous.mul (hc i)).intervalIntegrable 0 1
  simp_rw [he]
  rw [← intervalIntegral.integral_finsetSum hi,← reference_by_parts hp hχ r]
  apply intervalIntegral.integral_congr
  intro t _
  have hj (i : ι) (_ : i ∈ Finset.univ) : Integrable (f i t) (volumeOf (ρ t)) :=
    KEnergy.integrable_volume (hp.positive t) (smoothSlice (hf i) (t:=t) univ_mem).1
  dsimp only
  rw [← Finset.mul_sum,← integral_finsetSum _ hj]
  apply congrArg (χ t * ·)
  apply integral_congr_ae
  filter_upwards with y
  unfold f
  rw [← Finset.sum_mul,hs y,one_mul]

end ComplexFiberBundle.Geometry.Mabuchi.BB
end