import ComplexFiberBundle.Geometry.Mabuchi.BBWindowLevi
import ComplexFiberBundle.Geometry.Mabuchi.BBMaxFlux
import ComplexFiberBundle.Geometry.Mabuchi.StripDensity
import ComplexFiberBundle.Geometry.Mabuchi.StripPatchAE
import ComplexFiberBundle.Geometry.Mabuchi.StripUniformBound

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
open Equivariant HolomorphicVariation Orbit
open Delta
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℕ → ℝ → Forms n Y} {U : ℝ → Y → ℝ}
    {V : ℕ → ℝ → Y → ℝ} {η : Y → ℝ} {χ : ℝ → ℝ} {A C : ℝ}

open scoped NNReal
open Metric

/-- Interior first derivatives with a Lipschitz bound uniform in the open
time interval. No bound for the inverse metric is imposed. -/
structure StripBounds (n : ℕ) {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] (U : ℝ → Y → ℝ) : Prop where
  start : SmoothPotential (n:=n) (U 0)
  finish : SmoothPotential (n:=n) (U 1)
  diff : ∀ c : Patch n Y, DifferentiableOn ℝ (localPath c U) (Ioo (0:ℝ) 1 ×ˢ c.dom)
  lip : ∀ (c : Patch n Y) (z : Coord n), z ∈ c.dom →
    ∃ r > (0:ℝ), ∃ L : ℝ≥0, LipschitzOnWith L
      (fderiv ℝ (localPath c U)) (Ioo (0:ℝ) 1 ×ˢ ball z r)

namespace VolumeWindow
variable (W : VolumeWindow Ω U)

theorem ae_ready (hp : ∀ j, PotentialPath Ω (ρ j) (V j)) (hs : StripApproximation Ω U V)
    (hU : StripBounds n U) (hη : tsupport η ⊆ W.c.param '' W.K) :
    ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod
      ((volumeOf Ω).restrict (tsupport η))), p.1 ∈ Icc (0:ℝ) 1 ∧
      ∃ z ∈ W.K, W.c.param z = p.2 ∧ W.Ready ρ p.1 z := by
  filter_upwards [strip_patch_ae (U:=U) (hp 0).base W.c W.compact W.dom hη
    (fun z hz => hU.lip W.c z (W.dom hz))] with p ht
  obtain ⟨ht,z,hz,he,hg⟩ := ht
  exact ⟨ht,z,hz,he,strip_density_tendsto hp hs W.potential hU.start hU.finish W.c
    (hU.diff W.c) ht (W.dom hz) (W.curv_eq z hz) hg⟩

variable (G : KernelLift W.c W.K W.data)

theorem compare_flux (hp : ∀ j, PotentialPath Ω (ρ j) (V j)) (hs : StripApproximation Ω U V)
    (hχ : TimeTest χ) (hη : SmoothPotential (n:=n) η) (hη₀ : ∀ y, 0 ≤ η y)
    (hsub : tsupport η ⊆ W.c.param '' W.K) (hC : 0 < C) (hr : RicciControl Ω C)
    (hmass : Tendsto (fun j => ∫ t in (0:ℝ)..1, χ t *
      ∫ y, acceleration (ρ j) (V j) t y ∂volumeOf (ρ j t)) atTop (𝓝 0))
    (A : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ᶠ N in atTop, ∀ᶠ j in atTop,
      -ε ≤ flux (ρ j) (V j) χ η (W.compare G (V j) A C R N) := by
  obtain ⟨K,_,hc,ha,hg,_⟩ := strip_uniform_bound hp hs
  filter_upwards [eventually_ge_atTop 1] with R hR
  filter_upwards [G.approx R hR] with N hN
  let E := ((N:ℝ)^2 + C) * ((n:ℝ) + 1)
  have hE : 0 ≤ E := by unfold E; positivity
  refine flux_max_eventually hp hχ hη hη₀ hc ha hg hE hmass
    (fun j => W.smooth_upper G (hp j).smooth R N)
    (fun j => W.smooth_floor (hp j).smooth A C) ?_ ?_ ε hε
  · intro j t ht y hy
    obtain ⟨z,hz,rfl⟩ := hsub hy
    refine le_trans ?_ (W.upper_lower G (hp j) R N t hz (hc j t ht _)
      (hN (t,z) ⟨ht,hz⟩).2)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hC.le) (by positivity))) (hc j t ht _)
  · intro j t ht y hy
    obtain ⟨z,hz,rfl⟩ := hsub hy
    refine le_trans ?_ (W.floor_lower (hp j) hr t hz (hc j t ht _) A)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))) (hc j t ht _)

/-- Local positivity in the limit. The kernel scales are frozen before
taking the limit of paths, so the fixed multiple of the total acceleration
mass vanishes. Both endpoint evaluations are included in the measure. -/
theorem cut_flux (hp : ∀ j, PotentialPath Ω (ρ j) (V j)) (hs : StripApproximation Ω U V)
    (hU : StripBounds n U) (hχ : TimeTest χ) (hη : SmoothPotential (n:=n) η)
    (hη₀ : ∀ y, 0 ≤ η y) (hsub : tsupport η ⊆ W.c.param '' W.K)
    (hC : 0 < C) (hr : RicciControl Ω C)
    (hmass : Tendsto (fun j => ∫ t in (0:ℝ)..1, χ t *
      ∫ y, acceleration (ρ j) (V j) t y ∂volumeOf (ρ j t)) atTop (𝓝 0))
    (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, -ε ≤ flux (ρ j) (V j) χ η (W.cut (ρ j) (V j) A C) := by
  obtain ⟨G⟩ := kernel_lift W.c W.compact W.inner W.sub W.data
  obtain ⟨K,hK,hc,ha,hg,hV,hρ⟩ := strip_uniform_bound hp hs
  obtain ⟨M,hM,hl⟩ := flux_lipschitz hp hη hχ hc ha hg
  let _ := Orbit.volume_finite (hp 0).base
  let μ := (volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod
    ((volumeOf Ω).restrict (tsupport η))
  have hx := W.entropy_limit G hp hs hK hV hρ μ (W.ae_ready hp hs hU hsub) A C
    ((ε/2)/M) (by positivity)
  have hy := W.compare_flux G hp hs hχ hη hη₀ hsub hC hr hmass A (ε / 2) (half_pos hε)
  obtain ⟨R,hR,hR'⟩ := (hx.and hy).exists
  obtain ⟨N,hN,hN'⟩ := (hR.and hR').exists
  filter_upwards [hN,hN'] with j hj hj'
  have h := hl j _ _ (W.continuous_cut (hp j) A C)
    (W.continuous_compare G (hp j).smooth A C R N)
  have h₁ := h.trans (mul_le_mul_of_nonneg_left hj hM.le)
  rw [mul_div_cancel₀ _ hM.ne'] at h₁
  linarith only [(abs_le.mp h₁).1,hj']

end VolumeWindow
end ComplexFiberBundle.Geometry.Mabuchi.BB
end
