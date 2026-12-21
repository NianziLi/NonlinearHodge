import NonlinearBKNMorphism.Analysis.Integration.AtlasDensity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The density transformation law from the integral formula alone

Pull a compactly supported test on a chart overlap through the change
of coordinates. The two transfer formulas identify the integral against
the ratio of the chart Jacobians with the integral against the absolute
determinant. Continuity upgrades the equality to every point.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Filter Set MeasureTheory TopologicalSpace
open scoped Manifold Topology ContDiff

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {ν : Measure E} [ν.IsAddHaarMeasure]

namespace DensityChart

section Tests

variable {U : Set E} {g : E → ℝ}

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem regular_test {K : Set E} (ho : IsOpen U) (hc : ContinuousOn g U)
    (hk : IsCompact K) (hu : K ⊆ U) (hs : Function.support g ⊆ K) :
    Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ U := by
  have h : tsupport g ⊆ K := closure_minimal hs hk.isClosed
  refine ⟨continuous_iff_continuousAt.mpr ?_, hk.of_isClosed_subset (isClosed_tsupport _) h,
    h.trans hu⟩
  intro x
  by_cases hx : x ∈ U
  · exact hc.continuousAt (ho.mem_nhds hx)
  · have hn : x ∈ Kᶜ := fun he => hx (hu he)
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hn] with z hz
    exact not_not.mp fun he => hz (hs he)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem mul_test (ho : IsOpen U) (hg : Continuous g) (hk : HasCompactSupport g)
    (hu : tsupport g ⊆ U) {r : E → ℝ} (hr : ContinuousOn r U) :
    Continuous (fun z => g z * r z) ∧ HasCompactSupport (fun z => g z * r z) ∧
    tsupport (fun z => g z * r z) ⊆ U := by
  apply regular_test ho (hg.continuousOn.mul hr) hk hu
  intro z hz
  exact subset_tsupport g fun h => hz (by simp [h])

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem push_test (e : OpenPartialHomeomorph E E) (hg : Continuous g)
    (hk : HasCompactSupport g) (hu : tsupport g ⊆ e.source) :
    ∃ f : E → ℝ, Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ e.target ∧
      ∀ z ∈ e.source, f (e z) = g z := by
  classical
  let f := e.target.indicator (g ∘ e.symm)
  have hc : ContinuousOn f e.target :=
    (hg.comp_continuousOn e.symm.continuousOn).congr (fun _ hz => indicator_of_mem hz _)
  have him : IsCompact (e '' tsupport g) := hk.image_of_continuousOn (e.continuousOn.mono hu)
  have hsub : e '' tsupport g ⊆ e.target := image_subset_iff.mpr fun _ hz => e.map_source (hu hz)
  have hs : Function.support f ⊆ e '' tsupport g := by
    intro z hz
    have ht : z ∈ e.target := by
      by_contra hn
      exact hz (indicator_of_notMem hn _)
    refine ⟨e.symm z, subset_tsupport g ?_, e.right_inv ht⟩
    intro h
    exact hz ((indicator_of_mem ht _).trans h)
  obtain ⟨h₁,h₂,h₃⟩ := regular_test e.open_target hc him hsub hs
  refine ⟨f,h₁,h₂,h₃,fun z hz => ?_⟩
  simp only [f, indicator_of_mem (e.map_source hz), Function.comp_apply, e.left_inv hz]

end Tests


variable (c d : DensityChart μ ν)

private def ratio (z : E) : ℝ := d.jac (c.chart.symm z) / c.jac (c.chart.symm z)

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [ν.IsAddHaarMeasure] in
private theorem ratio_continuous (hc : ContinuousOn c.jac c.chart.source)
    (hd : ContinuousOn d.jac d.chart.source) :
    ContinuousOn (ratio c d) (c.chart.symm.trans d.chart).source := by
  have ht : ContinuousOn c.chart.symm (c.chart.symm.trans d.chart).source :=
    c.chart.symm.continuousOn.mono inter_subset_left
  exact (hd.comp ht fun _ hz => hz.2).div
    (hc.comp ht fun _ hz => c.chart.map_target hz.1)
    (fun z hz => (c.positive _ (c.chart.map_target hz.1)).ne')

omit [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [ν.IsAddHaarMeasure] in
private theorem transfer_pair (hc : ContinuousOn c.jac c.chart.source)
    (hd : ContinuousOn d.jac d.chart.source) {g : E → ℝ} (hg : Continuous g)
    (hk : HasCompactSupport g) (hu : tsupport g ⊆ (c.chart.symm.trans d.chart).source) :
    ∃ f : E → ℝ, tsupport f ⊆ (c.chart.symm.trans d.chart).target ∧
      (∀ z ∈ (c.chart.symm.trans d.chart).source, f ((c.chart.symm.trans d.chart) z) = g z) ∧
      (∫ z, g z * ratio c d z ∂ν) = ∫ z, f z ∂ν := by
  let e := c.chart.symm.trans d.chart
  obtain ⟨f,hf,hk',hu',he⟩ := push_test e hg hk hu
  obtain ⟨h₁,h₂,h₃⟩ := mul_test e.open_source hg hk hu (ratio_continuous c d hc hd)
  refine ⟨f,hu',he,?_⟩
  rw [← (c.transfer _ h₁ h₂ (h₃.trans inter_subset_left)).2,
    ← (d.transfer f hf hk' (hu'.trans inter_subset_left)).2]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ c.chart.source
  · by_cases hy : x ∈ d.chart.source
    · have he' : c.chart x ∈ e.source := ⟨c.chart.map_source hx, by
        change c.chart.symm (c.chart x) ∈ d.chart.source
        rwa [c.chart.left_inv hx]⟩
      have hg' : f (d.chart x) = g (c.chart x) := by
        have h := he _ he'
        change f (d.chart (c.chart.symm (c.chart x))) = _ at h
        rwa [c.chart.left_inv hx] at h
      simp only [ratio, c.chart.left_inv hx, hg']
      rw [mul_left_comm, ← mul_div_assoc, mul_comm (c.jac x),
        mul_div_cancel_right₀ _ (c.positive _ hx).ne', mul_comm]
    · have hz : g (c.chart x) = 0 := by
        by_contra h
        have ht : c.chart.symm (c.chart x) ∈ d.chart.source := (hu (subset_tsupport g h)).2
        exact hy (by rwa [c.chart.left_inv hx] at ht)
      simp only [hz, d.outside x hy, zero_mul, mul_zero]
  · simp only [c.outside x hx, zero_mul]
    by_cases hy : x ∈ d.chart.source
    · have hz : f (d.chart x) = 0 := by
        by_contra h
        have ht : d.chart.symm (d.chart x) ∈ c.chart.source := (hu' (subset_tsupport f h)).2
        exact hx (by rwa [d.chart.left_inv hy] at ht)
      rw [hz, mul_zero]
    · rw [d.outside x hy, zero_mul]


private theorem ratio_eq (hc : ContinuousOn c.jac c.chart.source)
    (hd : ContinuousOn d.jac d.chart.source)
    (smooth : ContDiffOn ℝ 1 (d.chart ∘ c.chart.symm) (c.chart.symm.trans d.chart).source) :
    EqOn (ratio c d) (fun z => |(fderiv ℝ (d.chart ∘ c.chart.symm) z).det|)
      (c.chart.symm.trans d.chart).source := by
  let e := c.chart.symm.trans d.chart
  let r := ratio c d
  let δ (z : E) := |(fderiv ℝ e z).det|
  have hr : ContinuousOn r e.source := ratio_continuous c d hc hd
  have hs : ContDiffOn ℝ 1 e e.source := smooth
  have hδ : ContinuousOn δ e.source :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hs.continuousOn_fderiv_of_isOpen e.open_source le_rfl)).abs
  have hm := e.open_source.measurableSet
  have he : ∀ᵐ z ∂ν, z ∈ e.source → (r - δ) z = 0 := by
    refine e.open_source.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hr.sub hδ).locallyIntegrableOn hm) ?_
    intro g h hg hu
    obtain ⟨f,hf,heq,hi⟩ := transfer_pair c d hc hd h.continuous hg hu
    have hd' : ∀ z ∈ e.source, HasFDerivWithinAt e (fderiv ℝ e z) e.source z := by
      intro z hz
      exact ((hs.differentiableOn one_ne_zero).differentiableAt
        (e.open_source.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt
    have hj := integral_image_eq_integral_abs_det_fderiv_smul ν hm hd' e.injOn f
    rw [e.image_source_eq_target, setIntegral_eq_integral_of_forall_compl_eq_zero
      (Function.support_subset_iff'.mp (subset_trans subset_closure hf))] at hj
    obtain ⟨hr₁,hr₂,-⟩ := mul_test e.open_source h.continuous hg hu hr
    obtain ⟨hd₁,hd₂,hd₃⟩ := mul_test e.open_source h.continuous hg hu hδ
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub (hr₁.integrable_of_hasCompactSupport hr₂)
      (hd₁.integrable_of_hasCompactSupport hd₂), sub_eq_zero]
    refine hi.trans (hj.trans ?_)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (Function.support_subset_iff'.mp (subset_trans subset_closure hd₃))]
    apply setIntegral_congr_fun hm
    intro z hz
    have hh : f (e z) = g z := heq z hz
    simp only [hh, smul_eq_mul, δ, mul_comm]
  have h : r =ᵐ[ν.restrict e.source] δ := by
    filter_upwards [ae_restrict_of_ae he, ae_restrict_mem hm] with z hz ht
    exact sub_eq_zero.mp (hz ht)
  exact Measure.eqOn_of_ae_eq h hr hδ (by rw [e.open_source.interior_eq]; exact subset_closure)

/-- Recover the exact transition law from the transfer identities for
compactly supported continuous functions. -/
theorem jac_change (hc : ContinuousOn c.jac c.chart.source)
    (hd : ContinuousOn d.jac d.chart.source)
    (smooth : ContDiffOn ℝ 1 (d.chart ∘ c.chart.symm) (c.chart.symm.trans d.chart).source)
    (x : X) (hx : x ∈ c.chart.source) (hy : x ∈ d.chart.source) :
    d.jac x = c.jac x * |(fderiv ℝ (d.chart ∘ c.chart.symm) (c.chart x)).det| := by
  have hz : c.chart x ∈ (c.chart.symm.trans d.chart).source :=
    ⟨c.chart.map_source hx, by
      change c.chart.symm (c.chart x) ∈ d.chart.source
      rwa [c.chart.left_inv hx]⟩
  have h := ratio_eq c d hc hd smooth hz
  simp only [ratio, c.chart.left_inv hx] at h
  rw [← h, mul_div_cancel₀ _ (c.positive x hx).ne']

end DensityChart

variable [ChartedSpace E X]

/-- Jacobian transformation for any two patches of a volume atlas. -/
theorem VolumeAtlas.jac_change (A : VolumeAtlas μ ν)
    (regular : ∀ i, ContinuousOn (A.patch i).jac (A.patch i).chart.source)
    (smooth : ∀ i j, ContDiffOn ℝ 1 ((A.patch j).chart ∘ (A.patch i).chart.symm)
      ((A.patch i).chart.symm.trans (A.patch j).chart).source)
    (i j : Fin A.count) (x : X) (hi : x ∈ (A.patch i).chart.source)
    (hj : x ∈ (A.patch j).chart.source) :
    (A.patch j).jac x = (A.patch i).jac x *
      |(fderiv ℝ ((A.patch j).chart ∘ (A.patch i).chart.symm) ((A.patch i).chart x)).det| :=
  (A.patch i).jac_change (A.patch j) (regular i) (regular j) (smooth i j) x hi hj

end NonlinearBKNMorphism.Bochner
