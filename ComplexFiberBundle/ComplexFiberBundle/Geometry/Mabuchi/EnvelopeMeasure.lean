import ComplexFiberBundle.Geometry.Mabuchi.EnvelopeBounds
import ComplexFiberBundle.Geometry.Mabuchi.KahlerVolumeCharts
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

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
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {a : ℝ → Y → ℝ} {t : ℝ}

theorem Subgeodesic.continuous (ha : Subgeodesic Ω u v a) (ht : t ∈ Ioo (0:ℝ) 1) :
    Continuous (a t) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨c,_,hc⟩ := smoothPatchCover (n := n) y
  obtain ⟨hd,_,hr⟩ := readSpec c hc
  have h : ContinuousAt (localPath c a) (t,reader c y) :=
    (ha.smooth c).continuousOn.continuousAt
      ((isOpen_Ioo.prod c.openDom).mem_nhds ⟨ht,hd⟩)
  have ht' : ContinuousAt (fun z => (t,reader c z)) y :=
    continuousAt_const.prodMk hr.continuousAt
  have h' : ContinuousAt (fun z => localPath c a (t,reader c z)) y :=
    h.tendsto.comp ht'.tendsto
  apply h'.congr_of_eventuallyEq
  filter_upwards [c.openImage.mem_nhds hc] with z hz
  exact congrArg (a t) (readSpec c hz).2.1.symm

variable [CompactSpace Y]

theorem envelope_lowerSemicontinuous (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (ht : t ∈ Ioo (0:ℝ) 1) : LowerSemicontinuous (envelope Ω u v t) := by
  intro y b hb
  obtain ⟨_,⟨a,ha,rfl⟩,h⟩ := exists_lt_of_lt_csSup (values_nonempty hu hv t y) hb
  filter_upwards [((ha.continuous ht).tendsto y).eventually (Ioi_mem_nhds h)] with z hz
  exact lt_of_lt_of_le hz (ha.le_envelope (Ioo_subset_Icc_self ht) z)

theorem envelope_measurable (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (ht : t ∈ Icc (0:ℝ) 1) : Measurable (envelope Ω u v t) := by
  rcases ht.1.eq_or_lt with h|h
  · subst t
    rw [funext (envelope_start hu hv)]
    exact hu.smooth.1.measurable
  rcases ht.2.eq_or_lt with h'|h'
  · subst t
    rw [funext (envelope_finish hu hv)]
    exact hv.smooth.1.measurable
  exact (envelope_lowerSemicontinuous hu hv ⟨h,h'⟩).measurable

theorem envelope_integrable (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (ht : t ∈ Icc (0:ℝ) 1) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable (envelope Ω u v t) μ := by
  obtain ⟨M,_,h⟩ := endpoint_bound hu hv
  have hub : Continuous (chord u v t) :=
    (continuous_const.mul hu.smooth.1).add (continuous_const.mul hv.smooth.1)
  have hlb : Continuous (fun y => u y + (-M*t+0)) := hu.smooth.1.add continuous_const
  obtain ⟨B,h₁⟩ := isCompact_univ.bddBelow_image hlb.continuousOn
  obtain ⟨C,h₂⟩ := isCompact_univ.bddAbove_image hub.continuousOn
  apply Integrable.of_bound (envelope_measurable hu hv ht).aestronglyMeasurable (max (-B) C)
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_le]
  have hlo : B ≤ u y + (-M*t+0) := h₁ (mem_image_of_mem _ (mem_univ y))
  have hup : chord u v t y ≤ C := h₂ (mem_image_of_mem _ (mem_univ y))
  exact ⟨(neg_le.mpr (le_max_left _ _)).trans (hlo.trans ((left_barrier hu h).le_envelope ht y)),
    (envelope_le_chord hu hv ht y).trans (hup.trans (le_max_right _ _))⟩

private theorem speed_measurable (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) {S : Set ℝ} [NeBot (𝓝[S] b)]
    (hs : Ioo (0:ℝ) 1 ∈ 𝓝[S] b)
    {d : Y → ℝ} (hd : ∀ y, HasDerivWithinAt (fun t => envelope Ω u v t y) (d y) S b)
    (hn : b ∉ S) : Measurable d := by
  classical
  let g := fun t : ℝ => if t ∈ Ioo (0:ℝ) 1 then
    (fun y => slope (fun s => envelope Ω u v s y) b t) else (fun _ : Y => (0:ℝ))
  apply measurable_of_tendsto_metrizable' (f := g) (𝓝[S] b)
  · intro t
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · simp only [g,ite_eq_left ht,slope_def_field]
      exact ((envelope_measurable hu hv (Ioo_subset_Icc_self ht)).sub
        (envelope_measurable hu hv hb)).div_const _
    · simp only [g,ite_eq_right ht]
      exact measurable_const
  · apply tendsto_pi_nhds.mpr
    intro y
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hd y)
    rw [sdiff_singleton_eq_self hn] at h
    apply h.congr'
    filter_upwards [hs] with t ht
    simp only [g,ite_eq_left ht]

theorem start_measurable (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    Measurable (startSpeed Ω u v) :=
  speed_measurable hu hv (left_mem_Icc.mpr zero_le_one)
    (Ioo_mem_nhdsGT zero_lt_one) (start_deriv hu hv) (by simp)

theorem finish_measurable (hu : Endpoint Ω u) (hv : Endpoint Ω v) :
    Measurable (finishSpeed Ω u v) :=
  speed_measurable hu hv (right_mem_Icc.mpr zero_le_one)
    (Ioo_mem_nhdsLT zero_lt_one) (finish_deriv hu hv) (by simp)

theorem start_integrable (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (μ : Measure Y) [IsFiniteMeasure μ] : Integrable (startSpeed Ω u v) μ := by
  obtain ⟨M,_,h⟩ := speeds_uniform hu hv
  exact Integrable.of_bound (start_measurable hu hv).aestronglyMeasurable M
    (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using (h y).1)

theorem finish_integrable (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (μ : Measure Y) [IsFiniteMeasure μ] : Integrable (finishSpeed Ω u v) μ := by
  obtain ⟨M,_,h⟩ := speeds_uniform hu hv
  exact Integrable.of_bound (finish_measurable hu hv).aestronglyMeasurable M
    (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using (h y).2)

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
