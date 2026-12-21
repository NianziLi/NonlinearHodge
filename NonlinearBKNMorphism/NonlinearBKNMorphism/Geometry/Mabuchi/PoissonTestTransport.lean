import NonlinearBKNMorphism.Geometry.Mabuchi.DensityDivergence
import Mathlib
import NonlinearBKNMorphism.Geometry.Mabuchi.DistributionalHolomorphicDefect
import NonlinearBKNMorphism.Geometry.KahlerFibrations.WeakPrimitiveInLowDimension
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexRegularity

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology ENNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional

namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {A : Forms n Y}

/-- Positivity in all dimensions, including zero, in the real coordinate frame. -/
lemma density_pos_at (hA : Kahler A) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    0 < symplecticDensity (A c z) :=
  (kahlerGradientIn_spec ((hA.1 c).2.2 z hz).2.2.1 0).1

lemma smooth_density_at (hA : Kahler A) (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    ContDiffAt ℝ ∞ (fun x => symplecticDensity (A c x)) z :=
  densityContDiffAt (hA.1 c) c.openDom hz

lemma density_test (hA : Kahler A) (c : Patch n Y) {ψ : Coord n → ℝ} (hψ : Test c ψ) :
    Test c (fun x => ψ x / symplecticDensity (A c x)) := by
  have hs : Function.support (fun x => ψ x / symplecticDensity (A c x)) ⊆ Function.support ψ := by
    intro x hx h
    exact hx (by simp only [h,zero_div])
  have ht : tsupport (fun x => ψ x / symplecticDensity (A c x)) ⊆ c.dom :=
    (closure_mono hs).trans hψ.2.2
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hψ.2.1.mono hs,ht⟩
  intro x
  by_cases hx : x ∈ c.dom
  · exact hψ.1.contDiffAt.div (smooth_density_at hA c hx) (density_pos_at hA c hx).ne'
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (ht h)))

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [T2Space Y]

/-- Zero extension of a coordinate test function. Off the chart it is locally
zero, since the support has compact image strictly inside the chart. -/
lemma scalar_of_test (c : Patch n Y) {f : Coord n → ℝ} (hf : Test c f) :
    ∃ φ : Scalar n Y, (∀ z ∈ c.dom, φ.val (c.param z) = f z) ∧
      ∀ y ∉ c.param '' c.dom, φ.val =ᶠ[𝓝 y] 0 := by
  obtain ⟨r,hr,hro⟩ := patchInverse c
  let F := (c.param '' c.dom).indicator (f ∘ r)
  have he (z : Coord n) (hz : z ∈ c.dom) : F (c.param z) = f z := by
    unfold F
    rw [indicator_of_mem (mem_image_of_mem _ hz),
      Function.comp_apply,hr z hz]
  have hc : IsCompact (c.param '' tsupport f) := hf.2.1.isCompact.image_of_continuousOn
    (fun z hz => (c.hol z (hf.2.2 hz)).continuousAt.continuousWithinAt)
  have hzero (y : Y) (hy : y ∉ c.param '' c.dom) : F =ᶠ[𝓝 y] 0 := by
    have h : y ∉ c.param '' tsupport f := fun h => hy (image_mono hf.2.2 h)
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h] with t ht
    by_cases hi : t ∈ c.param '' c.dom
    · obtain ⟨z,hz,rfl⟩ := hi
      exact (he z hz).trans (image_eq_zero_of_notMem_tsupport
        (fun h => ht (mem_image_of_mem _ h)))
    · exact indicator_of_notMem hi _
  have hd (d : Patch n Y) (z : Coord n) (hz : z ∈ d.dom) :
      ContDiffAt ℝ ∞ (F ∘ d.param) z := by
    by_cases h : d.param z ∈ c.param '' c.dom
    · have hn : ∀ᶠ x in 𝓝 z, d.param x ∈ c.param '' c.dom :=
        (d.hol z hz).continuousAt.tendsto (c.openImage.mem_nhds h)
      have ht : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ (r ∘ d.param) x := by
        filter_upwards [hn,d.openDom.mem_nhds hz] with x hx hx'
        exact mdifferentiableAt_iff_differentiableAt.mp
          ((hro (d.param x) hx).2.2.comp x (d.hol x hx'))
      have hs := NonlinearHodge.PaperGeometry.MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt ht
      apply (hf.1.contDiffAt.comp z hs).congr_of_eventuallyEq
      filter_upwards [hn] with x hx
      exact indicator_of_mem hx _
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hzero _ h).comp_tendsto (d.hol z hz).continuousAt.tendsto)
  have hF := (smoothPotential_iff_chartwise (n := n) F).mpr
    (fun d z hz => (hd d z hz).contDiffWithinAt)
  exact ⟨⟨F,hF.1,hd⟩,he,hzero⟩

omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [T2Space Y] in
/-- Lebesgue coordinates for the Kähler volume on this chart. -/
lemma kahler_patch_integral (hA : Kahler A) (c : Patch n Y)
    {g : Y → ℝ} (hg : Continuous g) (h0 : ∀ y ∉ c.param '' c.dom, g y = 0) :
    (∫ y, g y ∂kahlerVolume A) =
      ∫ z in c.dom, symplecticDensity (A c z) • g (c.param z) ∂chartLebesgue n := by
  let ν := (chartLebesgue n).restrict c.dom
  let D := fun z => ENNReal.ofReal (symplecticDensity (A c z))
  have hρ : ContinuousOn (fun z => symplecticDensity (A c z)) c.dom := fun z hz =>
    (smooth_density_at hA c hz).continuousAt.continuousWithinAt
  have hD : AEMeasurable D ν := (hρ.aemeasurable c.openDom.measurableSet).ennreal_ofReal
  have hc : ContinuousOn c.param c.dom := fun z hz =>
    (c.hol z hz).continuousAt.continuousWithinAt
  have hm : AEMeasurable c.param (ν.withDensity D) :=
    (hc.aemeasurable c.openDom.measurableSet).mono_ac (withDensity_absolutelyContinuous ν D)
  have hp : (kahlerVolume A).restrict (c.param '' c.dom) = Measure.map c.param (ν.withDensity D) := by
    ext S hS
    have he : c.dom ∩ c.param ⁻¹' (S ∩ c.param '' c.dom) = c.param ⁻¹' S ∩ c.dom := by
      ext z
      exact ⟨fun hz => ⟨hz.2.1,hz.1⟩,fun hz => ⟨hz.2,hz.1,mem_image_of_mem _ hz.2⟩⟩
    rw [Measure.restrict_apply hS,
      volume_in_chart hA c (hS.inter c.openImage.measurableSet) inter_subset_right,he,
      Measure.map_apply_of_aemeasurable hm hS, withDensity_apply']
    unfold ν
    rw [Measure.restrict_restrict' c.openDom.measurableSet]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, hp,
    integral_map hm hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hD (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem c.openDom.measurableSet] with z hz
  simp only [D,ENNReal.toReal_ofReal (density_pos_at hA c hz).le]

variable [CompactSpace Y]

/-- A single global scalar test, with its coordinate formula and its zero
extension, works against every continuous vector field. The single density
factor on the vector argument comes from the real volume measure. -/
theorem poisson_test_transport (hA : Kahler A) (c : Patch n Y) {ψ : Coord n → ℝ} (hψ : Test c ψ) :
    ∃ φ : Scalar n Y,
      (∀ z ∈ c.dom, φ.val (c.param z) = ψ z / symplecticDensity (A c z)) ∧
      (∀ y ∉ c.param '' c.dom, φ.val y = 0) ∧
      ∀ W : poissonFields n Y, poissonFieldPair A W (poissonGrad hA φ) =
        ∫ z, fderiv ℝ (fun x => ψ x / symplecticDensity (A c x)) z
          (symplecticDensity (A c z) • W.val c z) ∂chartLebesgue n := by
  let f := fun x => ψ x / symplecticDensity (A c x)
  have hf : Test c f := density_test hA c hψ
  obtain ⟨φ,he,h0⟩ := scalar_of_test c hf
  refine ⟨φ,he,fun y hy => (h0 y hy).eq_of_nhds,?_⟩
  intro W
  let g := poissonMetric A (poissonGrad hA φ).val W.val
  have hg : Continuous g :=
    continuous_poissonMetric hA (poissonGrad hA φ).property.1 W.property.1
      (poissonGrad hA φ).property.2.1 W.property.2.1
  have hg' (d : Patch n Y) (z : Coord n) (hz : z ∈ d.dom) :
      g (d.param z) = fderiv ℝ (φ.val ∘ d.param) z (W.val d z) := by
    unfold g
    rw [poissonMetric_in_patch hA (poissonGrad hA φ).property.1 W.property.1 d z hz,
      poissonGrad_in_patch hA φ d z hz]
    exact (kahlerGradientIn_spec ((hA.1 d).2.2 z hz).2.2.1 _).2 _
  have hg0 (y : Y) (hy : y ∉ c.param '' c.dom) : g y = 0 := by
    obtain ⟨d,z,hz,rfl⟩ := patch_cover (n := n) y
    have hz0 : φ.val ∘ d.param =ᶠ[𝓝 z] 0 :=
      (h0 _ hy).comp_tendsto (d.hol z hz).continuousAt.tendsto
    rw [hg' d z hz,hz0.fderiv_eq,fderiv_zero]
    rfl
  rw [poissonFieldPair_comm hA,poissonFieldPair,kahler_patch_integral hA c hg hg0]
  have hout (z : Coord n) (hz : z ∉ c.dom) :
      fderiv ℝ f z (symplecticDensity (A c z) • W.val c z) = 0 := by
    rw [W.property.2.2 c z hz,smul_zero,map_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem c.openDom.measurableSet] with z hz
  have he' : φ.val ∘ c.param =ᶠ[𝓝 z] f := by
    filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact he w hw
  rw [hg' c z hz,he'.fderiv_eq,map_smul]

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
end
