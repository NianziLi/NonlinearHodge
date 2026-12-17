import ComplexFiberBundle.Geometry.Mabuchi.BBTestRegular
import ComplexFiberBundle.Geometry.Mabuchi.WeakMass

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
    {Ω P Q : Forms n Y} {p q v w : Y → ℝ}

open WeakGeodesic

private lemma acceleration_cont {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}
    (hp : PotentialPath Ω ρ U) :
    Continuous (fun t => ∫ y, acceleration ρ U t y ∂volumeOf (ρ t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (integral_deriv hp.base hp.smooth hp.positive hp.regular hp.equation
      (smooth_D hp.smooth hp.positive hp.regular (smooth_time hp.smooth)) t).continuousAt

theorem acceleration_integral_eq {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}
    (hp : PotentialPath Ω ρ U) :
    (∫ t in (0:ℝ)..1, ∫ y, acceleration ρ U t y ∂volumeOf (ρ t)) =
      (∫ y, timePotential U 1 y ∂kahlerVolume (ρ 1)) -
      ∫ y, timePotential U 0 y ∂kahlerVolume (ρ 0) := by
  have hd := integral_deriv hp.base hp.smooth hp.positive hp.regular hp.equation
    (smooth_time hp.smooth)
  rw [← dV_eq_kahlerVolume (hp.positive 1),← dV_eq_kahlerVolume (hp.positive 0),
    ← volumeOf_eq_dV (hp.positive 1),← volumeOf_eq_dV (hp.positive 0)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((acceleration_cont hp).intervalIntegrable 0 1)

variable {ρ : ℕ → ℝ → Forms n Y} {U : ℕ → ℝ → Y → ℝ} {χ : ℝ → ℝ}

/-- The nonnegative total acceleration tends to zero when the limiting
endpoint mean speeds are ordered in the opposite direction. Uniform
convergence of volume densities is unnecessary. -/
theorem acceleration_mass (hΩ : Kahler Ω)
    (hP : RepresentsForm Ω P p) (hQ : RepresentsForm Ω Q q)
    (hp : ∀ j, PotentialPath Ω (ρ j) (U j))
    (ha : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, 0 ≤ acceleration (ρ j) (U j) t y)
    (hu₀ : TendstoUniformly (fun j => U j 0) p atTop)
    (hu₁ : TendstoUniformly (fun j => U j 1) q atTop)
    (hv : Continuous v) (hw : Continuous w)
    (hv₀ : TendstoUniformly (fun j => timePotential (U j) 0) v atTop)
    (hv₁ : TendstoUniformly (fun j => timePotential (U j) 1) w atTop)
    (hmean : (∫ y, w y ∂kahlerVolume Q) ≤ ∫ y, v y ∂kahlerVolume P) :
    Tendsto (fun j => ∫ t in (0:ℝ)..1, ∫ y, acceleration (ρ j) (U j) t y ∂volumeOf (ρ j t))
      atTop (𝓝 0) := by
  have hA (t : ℝ) (j : ℕ) : RepresentsForm Ω (ρ j t) (U j t) :=
    ⟨smoothSlice (hp j).smooth univ_mem,(hp j).positive t,(hp j).equation t⟩
  have h₀ := volume_tendsto hΩ hP (hA 0) hu₀ hv
    (fun j => (smoothTime (hp j).smooth (t := 0) univ_mem).1) hv₀
  have h₁ := volume_tendsto hΩ hQ (hA 1) hu₁ hw
    (fun j => (smoothTime (hp j).smooth (t := 1) univ_mem).1) hv₁
  have ht : Tendsto
      (fun j => ∫ t in (0:ℝ)..1, ∫ y, acceleration (ρ j) (U j) t y ∂volumeOf (ρ j t))
      atTop (𝓝 ((∫ y, w y ∂kahlerVolume Q) - ∫ y, v y ∂kahlerVolume P)) :=
    (h₁.sub h₀).congr' (Eventually.of_forall fun j => (acceleration_integral_eq (hp j)).symm)
  have hpos : 0 ≤ (∫ y, w y ∂kahlerVolume Q) - ∫ y, v y ∂kahlerVolume P :=
    ge_of_tendsto ht (Eventually.of_forall fun j =>
      intervalIntegral.integral_nonneg zero_le_one fun t h =>
        integral_nonneg (ha j t h))
  rwa [le_antisymm (sub_nonpos.mpr hmean) hpos] at ht

theorem weighted_acceleration_mass (hΩ : Kahler Ω)
    (hP : RepresentsForm Ω P p) (hQ : RepresentsForm Ω Q q)
    (hp : ∀ j, PotentialPath Ω (ρ j) (U j))
    (ha : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, 0 ≤ acceleration (ρ j) (U j) t y)
    (hu₀ : TendstoUniformly (fun j => U j 0) p atTop)
    (hu₁ : TendstoUniformly (fun j => U j 1) q atTop)
    (hv : Continuous v) (hw : Continuous w)
    (hv₀ : TendstoUniformly (fun j => timePotential (U j) 0) v atTop)
    (hv₁ : TendstoUniformly (fun j => timePotential (U j) 1) w atTop)
    (hmean : (∫ y, w y ∂kahlerVolume Q) ≤ ∫ y, v y ∂kahlerVolume P)
    (hχ : TimeTest χ) :
    Tendsto (fun j => ∫ t in (0:ℝ)..1, χ t *
        ∫ y, acceleration (ρ j) (U j) t y ∂volumeOf (ρ j t)) atTop (𝓝 0) := by
  have ht := acceleration_mass hΩ hP hQ hp ha hu₀ hu₁ hv hw hv₀ hv₁ hmean
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hχ.smooth.continuous.continuousOn
  have h' := ht.const_mul (χ s)
  rw [mul_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' ?_ ?_
  · intro j
    exact intervalIntegral.integral_nonneg zero_le_one fun t h =>
      mul_nonneg (hχ.nonneg _ h) (integral_nonneg (ha j t h))
  · intro j
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    have h := acceleration_cont (hp j)
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hχ.smooth.continuous.mul h).intervalIntegrable 0 1)
      ((continuous_const.mul h).intervalIntegrable 0 1) ?_
    exact fun t h => mul_le_mul_of_nonneg_right (hs h) (integral_nonneg (ha j t h))

end ComplexFiberBundle.Geometry.Mabuchi.BB
end