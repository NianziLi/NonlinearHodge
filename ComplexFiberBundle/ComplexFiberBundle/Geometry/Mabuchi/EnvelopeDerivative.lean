import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeTest
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}



open MeasureTheory

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y]

private theorem integrate_speed (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (μ : Measure Y) [IsFiniteMeasure μ] {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) {S : Set ℝ}
    (hs : Ioo (0:ℝ) 1 ∈ 𝓝[S] b)
    {d : Y → ℝ} (hd : ∀ y, HasDerivWithinAt (fun t => envelope Ω u v t y) (d y) S b)
    (hn : b ∉ S)
    {M : ℝ} (hM : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y,
      |slope (fun a => envelope Ω u v a y) b t| ≤ M) :
    HasDerivWithinAt (fun t => ∫ y, envelope Ω u v t y ∂μ) (∫ y, d y ∂μ) S b := by
  let f := fun t y => slope (fun a => envelope Ω u v a y) b t
  have h₁ : ∀ᶠ t in 𝓝[S] b, AEStronglyMeasurable (f t) μ := by
    filter_upwards [hs] with t ht
    simp only [f,slope_def_field]
    exact (((envelope_measurable hu hv (Ioo_subset_Icc_self ht)).sub
        (envelope_measurable hu hv hb)).div_const _).aestronglyMeasurable
  have h₂ : ∀ᶠ t in 𝓝[S] b, ∀ᵐ y ∂μ, ‖f t y‖ ≤ M := by
    filter_upwards [hs] with t ht
    exact Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hM t ht y
  have h₃ : ∀ᵐ y ∂μ, Tendsto (fun t => f t y) (𝓝[S] b) (𝓝 (d y)) := by
    filter_upwards with y
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hd y)
    rw [sdiff_singleton_eq_self hn] at h
    exact h
  rw [hasDerivWithinAt_iff_tendsto_slope,sdiff_singleton_eq_self hn]
  apply (tendsto_integral_filter_of_dominated_convergence
    (fun _ => M) h₁ h₂ (integrable_const M) h₃).congr'
  filter_upwards [hs] with t ht
  simp only [f,slope_def_field,integral_div]
  rw [integral_sub (envelope_integrable hu hv (Ioo_subset_Icc_self ht) μ)
    (envelope_integrable hu hv hb μ)]

/-- Differentiate the integral of the envelope at its initial endpoint.
The measure is arbitrary, in particular it may be the Kähler volume of
either endpoint or a fixed reference volume. -/
theorem integral_start_deriv (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (μ : Measure Y) [IsFiniteMeasure μ] :
    HasDerivWithinAt (fun t => ∫ y, envelope Ω u v t y ∂μ)
      (∫ y, startSpeed Ω u v y ∂μ) (Ioi 0) 0 := by
  obtain ⟨M,_,h⟩ := endpoint_bound hu hv
  apply integrate_speed hu hv μ (left_mem_Icc.mpr zero_le_one)
    (Ioo_mem_nhdsGT zero_lt_one) (start_deriv hu hv) (by simp) (M := M)
  intro t ht y
  obtain ⟨a,b⟩ := start_slope hu hv h y ht
  exact abs_le.mpr ⟨a,b.trans (by linarith [(abs_le.mp (h y)).1])⟩

theorem integral_finish_deriv (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (μ : Measure Y) [IsFiniteMeasure μ] :
    HasDerivWithinAt (fun t => ∫ y, envelope Ω u v t y ∂μ)
      (∫ y, finishSpeed Ω u v y ∂μ) (Iio 1) 1 := by
  obtain ⟨M,_,h⟩ := endpoint_bound hu hv
  apply integrate_speed hu hv μ (right_mem_Icc.mpr zero_le_one)
    (Ioo_mem_nhdsLT zero_lt_one) (finish_deriv hu hv) (by simp) (M := M)
  intro t ht y
  obtain ⟨a,b⟩ := finish_slope hu hv h y ht
  exact abs_le.mpr ⟨le_trans (by linarith [(abs_le.mp (h y)).2]) a,b⟩

theorem integral_convex (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (μ : Measure Y) [IsFiniteMeasure μ] :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun t => ∫ y, envelope Ω u v t y ∂μ) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx z hz α β hα hβ he
  have ht : α • x + β • z ∈ Icc (0:ℝ) 1 := (convex_Icc _ _) hx hz hα hβ he
  have h₁ := (envelope_integrable hu hv hx μ).const_mul α
  have h₂ := (envelope_integrable hu hv hz μ).const_mul β
  have h := integral_mono (envelope_integrable hu hv ht μ) (h₁.add h₂)
    (fun y => (envelope_convex hu hv y).2 hx hz hα hβ he)
  simp only [Pi.add_apply,integral_add h₁ h₂,integral_const_mul] at h
  exact h

theorem integral_chord_bounds (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (μ : Measure Y) [IsFiniteMeasure μ] :
    (∫ y, startSpeed Ω u v y ∂μ) ≤ (∫ y, v y ∂μ) - (∫ y, u y ∂μ) ∧
    (∫ y, v y ∂μ) - (∫ y, u y ∂μ) ≤ (∫ y, finishSpeed Ω u v y ∂μ) := by
  have h₁ : Integrable u μ := by
    rw [← funext (envelope_start hu hv)]
    exact envelope_integrable hu hv (left_mem_Icc.mpr zero_le_one) μ
  have h₂ : Integrable v μ := by
    rw [← funext (envelope_finish hu hv)]
    exact envelope_integrable hu hv (right_mem_Icc.mpr zero_le_one) μ
  obtain ⟨_,_,h⟩ := endpoint_bound hu hv
  rw [← integral_sub h₂ h₁]
  exact ⟨integral_mono (start_integrable hu hv μ) (h₂.sub h₁)
    (fun y => (speeds_bound hu hv h y).2.1),
    integral_mono (h₂.sub h₁) (finish_integrable hu hv μ)
    (fun y => (speeds_bound hu hv h y).2.2.1)⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
