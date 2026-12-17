import ComplexFiberBundle.Geometry.Mabuchi.BBMax
import ComplexFiberBundle.Geometry.Mabuchi.BBFluxContinuous

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
open IntegralTransport PotentialConnection Orbit Delta

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U h f q : ℝ → Y → ℝ} {η : Y → ℝ} {χ ψ : ℝ → ℝ}

/-- Transfer a lower bound on L through the Green identity. Only the
support of the nonnegative spatial test is relevant. -/
theorem flux_lower (hp : PotentialPath Ω ρ U) (hχ : TimeTest χ)
    (hη : SmoothPotential (n := n) η) (hη₀ : ∀ y, 0 ≤ η y)
    {D C : ℝ} (hC : ∀ y, η y ≤ C) (hD : 0 ≤ D)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ y, 0 ≤ acceleration ρ U t y)
    (hf : SmoothAlong (n := n) univ f)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ tsupport η,
      -D * acceleration ρ U t y ≤ L ρ U f t y) :
    -(D * C) * (∫ t in (0:ℝ)..1, χ t * ∫ y, acceleration ρ U t y ∂volumeOf (ρ t)) ≤
      flux ρ U χ η f := by
  have hs : SmoothAlong (n := n) univ (acceleration ρ U) :=
    smooth_D hp.smooth hp.positive hp.regular (smooth_time hp.smooth)
  have hv : SmoothAlong (n := n) univ (fun s y => η y * L ρ U f s y) :=
    fun p => (Aubin.along_const hη p).mul (smooth_L hp hf p)
  have h₁ := path_integral_continuous (h := acceleration ρ U) hp (continuous_joint hs)
  have h₂ := path_integral_continuous (h := fun s y => η y * L ρ U f s y)
    hp (continuous_joint hv)
  rw [flux_green hp hχ hη hf,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.mul (hχ.smooth.continuous.mul h₁)).intervalIntegrable _ _)
    ((hχ.smooth.continuous.mul h₂).intervalIntegrable _ _)
  intro t ht
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hχ.nonneg _ ht)
  change -(D*C) * (∫ y, acceleration ρ U t y ∂volumeOf (ρ t)) ≤
    ∫ y, η y * L ρ U f t y ∂volumeOf (ρ t)
  rw [← integral_const_mul]
  apply integral_mono
    ((volume_integrable (hp.positive t) (smoothSlice hs (t := t) univ_mem).1).const_mul _)
    (volume_integrable (hp.positive t) (smoothSlice hv (t := t) univ_mem).1)
  intro y
  have hu : η y * (-D * acceleration ρ U t y) ≤ η y * L ρ U f t y := by
    by_cases hy : y ∈ tsupport η
    · exact mul_le_mul_of_nonneg_left (hl t ht y hy) (hη₀ y)
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul]
  refine le_trans ?_ hu
  have hm := mul_nonneg (mul_nonneg hD (sub_nonneg.mpr (hC y))) (hc t ht y)
  linarith only [hm]

variable {g : ℕ → ℝ → Forms n Y} {V H F : ℕ → ℝ → Y → ℝ}

/-- Passage to a pointwise maximum in the flux inequality. The error
from the two common lower bounds vanishes with the acceleration mass. -/
theorem flux_max_eventually (hp : ∀ j, PotentialPath Ω (g j) (V j))
    (hχ : TimeTest χ) (hη : SmoothPotential (n := n) η) (hη₀ : ∀ y, 0 ≤ η y) {K : ℝ}
    (hc : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, 0 ≤ acceleration (g j) (V j) t y)
    (ha : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, timePotential (timePotential (V j)) t y ≤ K)
    (hg : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ (p : Patch n Y) x, x ∈ p.dom → ∀ w,
      g j t p x w (Complex.I • w) ≤ K * Ω p x w (Complex.I • w))
    {D : ℝ} (HD : 0 ≤ D)
    (hmass : Tendsto (fun j => ∫ t in (0:ℝ)..1, χ t *
      ∫ y, acceleration (g j) (V j) t y ∂volumeOf (g j t)) atTop (𝓝 0))
    (hh : ∀ j, SmoothAlong (n := n) univ (H j))
    (hf : ∀ j, SmoothAlong (n := n) univ (F j))
    (hL₁ : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y ∈ tsupport η,
      -D * acceleration (g j) (V j) t y ≤ L (g j) (V j) (H j) t y)
    (hL₂ : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y ∈ tsupport η,
      -D * acceleration (g j) (V j) t y ≤ L (g j) (V j) (F j) t y) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, -ε ≤
      flux (g j) (V j) χ η (fun t y => max (H j t y) (F j t y)) := by
  obtain ⟨M,hM,hu⟩ := flux_uniform hp hη hχ hc ha hg
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hη.1.continuousOn
  have he (y : Y) : η y ≤ C := (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact hC y (mem_univ _))
  intro ε hε
  let δ := (ε / 2) / M
  have hδ : 0 < δ := div_pos (half_pos hε) hM
  have hm := hmass.const_mul (D*C)
  rw [mul_zero] at hm
  filter_upwards [hm.eventually (Iio_mem_nhds (half_pos hε))] with j hj
  change (D*C) * (∫ t in (0:ℝ)..1, χ t *
    ∫ y, acceleration (g j) (V j) t y ∂volumeOf (g j t)) < ε / 2 at hj
  let m := fun t y => max (H j t y) (F j t y)
  obtain ⟨u,hs,hb,hl⟩ := smooth_max (hp j) (hh j) (hf j)
    (q := fun t y => -D * acceleration (g j) (V j) t y)
    (S := tsupport η) (fun t ht y _ => hc j t ht y) (hL₁ j) (hL₂ j) δ hδ
  have h₁ := flux_lower (hp j) hχ hη hη₀ he HD (hc j) hs hl
  have hcm : Continuous (Function.uncurry m) :=
    (continuous_joint (hh j)).max (continuous_joint (hf j))
  have h₂ := hu j u m (continuous_joint hs) hcm δ hδ.le (fun t _ y _ => hb t y)
  have hδ' : M * δ = ε / 2 := mul_div_cancel₀ _ hM.ne'
  rw [hδ'] at h₂
  change -ε ≤ flux (g j) (V j) χ η m
  linarith only [hj,h₁,(abs_le.mp h₂).2]

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
