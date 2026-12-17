import ComplexFiberBundle.Geometry.Mabuchi.StripBoundaryDerivative
import ComplexFiberBundle.Geometry.Mabuchi.RoofAlex
import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeTest
import Mathlib.Analysis.Convex.Continuous

noncomputable section
open Filter Set Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open MeasureTheory
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

variable [CompactSpace Y]

/-- The convex time traces are continuous up to both endpoints. -/
theorem envelope_time_continuous (hu : Endpoint Ω u) (hv : Endpoint Ω v) (y : Y) :
    ContinuousOn (fun t => envelope Ω u v t y) (Icc (0:ℝ) 1) := by
  intro t ht
  rcases ht.1.eq_or_lt with he|hl
  · subst t
    exact (continuousWithinAt_Ioi_iff_Ici.mp
      (start_deriv hu hv y).continuousWithinAt).mono Icc_subset_Ici_self
  rcases ht.2.eq_or_lt with he|hr
  · subst t
    exact (continuousWithinAt_Iio_iff_Iic.mp
      (finish_deriv hu hv y).continuousWithinAt).mono Icc_subset_Iic_self
  have h := (envelope_convex hu hv y).continuousOn_interior
  rw [interior_Icc] at h
  exact (h.continuousAt (isOpen_Ioo.mem_nhds ⟨hl,hr⟩)).continuousWithinAt

theorem envelope_end_smooth (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y)
    (t : ℝ) (ht : endTime t) (z : Coord n) (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun w => localPath c (envelope Ω u v) (t,w)) z := by
  rcases ht with rfl|rfl
  · simpa only [localPath,envelope_start hu hv,Function.comp_def] using
      (hu.smooth.2 c).contDiffAt (c.openDom.mem_nhds hz)
  · simpa only [localPath,envelope_finish hu hv,Function.comp_def] using
      (hv.smooth.2 c).contDiffAt (c.openDom.mem_nhds hz)

/-- A twice differentiable point has nonnegative mixed form. Test with
the quadratic contact polynomial perturbed by a positive definite form,
then let its coefficient tend to zero. -/
theorem envelope_mixed_at (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y)
    {p : StripPoint n} (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ c.dom) {D : Set (StripPoint n)}
    (hD : D ∈ 𝓝 p) (hd : DifferentiableOn ℝ (localPath c (envelope Ω u v)) D)
    (hx : DifferentiableAt ℝ (fderiv ℝ (localPath c (envelope Ω u v))) p) :
    Mixed Ω c (localPath c (envelope Ω u v)) p := by
  let U := localPath c (envelope Ω u v)
  intro a b w
  let J := fun ε : ℝ => 2 * Ω c p.2 w (Complex.I • w) +
    (fderiv ℝ (fderiv ℝ U) p (a,w) (a,w) +
      ε * alexForm (StripPoint n) (a,w) (a,w)) +
    (fderiv ℝ (fderiv ℝ U) p (b,Complex.I • w) (b,Complex.I • w) +
      ε * alexForm (StripPoint n) (b,Complex.I • w) (b,Complex.I • w))
  have hj : Continuous J := by unfold J; fun_prop
  have hpos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ J ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
    have ht : IsLocalMax (U - contactPoly U p ε) p := by
      filter_upwards [eventually_nhdsWithin_iff.mp (quadratic_support hD hd hx he)] with q hq
      by_cases h : q = p
      · subst q
        exact le_rfl
      simp only [Pi.sub_apply,contactPoly_self,sub_self,sub_nonpos]
      exact (hq h).2.le
    have hm := envelope_test hu hv c hp.1 hp.2
      (contactPoly_smooth U p ε).contDiffAt ht a b w
    change 0 ≤ 2 * Ω c p.2 w (Complex.I • w) +
      fderiv ℝ (fderiv ℝ (contactPoly U p ε)) p (a,w) (a,w) +
      fderiv ℝ (fderiv ℝ (contactPoly U p ε)) p (b,Complex.I • w) (b,Complex.I • w) at hm
    rw [contactPoly_hessian,contactPoly_hessian] at hm
    exact hm
  have h₀ : 0 ≤ J 0 := ge_of_tendsto (hj.continuousWithinAt (x := 0) (s := Ioi 0)) hpos
  simpa only [J,zero_mul,add_zero] using h₀

theorem envelope_mixed_ae (μ : Measure (StripPoint n)) [μ.IsAddHaarMeasure]
    (hu : Endpoint Ω u) (hv : Endpoint Ω v) (c : Patch n Y)
    {x : Coord n} {r : ℝ} (hs : ball x r ⊆ c.dom)
    (hd : DifferentiableOn ℝ (localPath c (envelope Ω u v)) (Ioo (0:ℝ) 1 ×ˢ ball x r))
    {L : ℝ≥0} (hl : LipschitzOnWith L (fderiv ℝ (localPath c (envelope Ω u v)))
      (Ioo (0:ℝ) 1 ×ˢ ball x r)) :
    ∀ᵐ p ∂μ, p ∈ Ioo (0:ℝ) 1 ×ˢ ball x r →
      DifferentiableAt ℝ (fderiv ℝ (localPath c (envelope Ω u v))) p ∧
      ∀ a b w, 0 ≤ mixedValue (Ω c) (localPath c (envelope Ω u v)) p a b w := by
  have ho : IsOpen (Ioo (0:ℝ) 1 ×ˢ ball x r) := isOpen_Ioo.prod isOpen_ball
  filter_upwards [hl.ae_differentiableWithinAt_of_mem (μ := μ)] with p h hp
  have hx := (h hp).differentiableAt (ho.mem_nhds hp)
  exact ⟨hx,envelope_mixed_at hu hv c ⟨hp.1,hs hp.2⟩ (ho.mem_nhds hp) hd hx⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
