import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedDensityDet
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedVolumeGluing
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff ENNReal

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow.Parabolic

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

/-- The local densities give the same mass on any measurable subset
of the overlap. The same basis is used for both Gram matrices and Haar
measures. -/
theorem volume_agree (g : X → Bil E) (a b : X) (W : Set X) (hW : MeasurableSet W)
    (h : W ⊆ (chartAt E a).source ∩ (chartAt E b).source) :
    (∫⁻ z in (chartAt E a).target ∩ (chartAt E a).symm ⁻¹' W,
      ENNReal.ofReal (chartVolumeDensity (metricInChart g a z))
        ∂(Module.finBasis ℝ E).addHaar) =
    ∫⁻ z in (chartAt E b).target ∩ (chartAt E b).symm ⁻¹' W,
      ENNReal.ofReal (chartVolumeDensity (metricInChart g b z))
        ∂(Module.finBasis ℝ E).addHaar := by
  let c := chartAt E a
  let d := chartAt E b
  let A := c.target ∩ c.symm ⁻¹' W
  let B := d.target ∩ d.symm ⁻¹' W
  let F := d ∘ c.symm
  let μ := (Module.finBasis ℝ E).addHaar
  let f := fun x z => ENNReal.ofReal (chartVolumeDensity (metricInChart g x z))
  have hA : MeasurableSet A := by
    have hm := (continuousOn_iff_continuous_domRestrict.mp c.continuousOn_symm).measurable hW
    have hd := (MeasurableEmbedding.subtype_coe c.open_target.measurableSet).measurableSet_image' hm
    convert hd using 1
    ext z
    constructor
    · exact fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩
    · rintro ⟨⟨z,hz⟩,hw,rfl⟩
      exact ⟨hz,hw⟩
  have hb {z : E} (hz : z ∈ A) : c.symm z ∈ d.source := (h hz.2).2
  have hi : InjOn F A := by
    intro z hz w hw he
    exact c.symm.injOn hz.1 hw.1 (d.injOn (hb hz) (hb hw) he)
  have him : F '' A = B := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨d.map_source (hb hz),?_⟩
      change d.symm (d (c.symm z)) ∈ W
      rw [d.left_inv (hb hz)]
      exact hz.2
    · intro hw
      have ht : d.symm w ∈ c.source := (h hw.2).1
      refine ⟨c (d.symm w),⟨c.map_source ht,?_⟩,?_⟩
      · change c.symm (c (d.symm w)) ∈ W
        rw [c.left_inv ht]
        exact hw.2
      · change d (c.symm (c (d.symm w))) = w
        rw [c.left_inv ht,d.right_inv hw.1]
  have hd : ∀ z ∈ A, HasFDerivWithinAt F (fderiv ℝ F z) A z := by
    intro z hz
    have hd := contDiffAt_chartTransition (c.map_target hz.1) (hb hz)
    rw [c.right_inv hz.1] at hd
    exact (hd.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  change (∫⁻ z in A, f a z ∂μ) = ∫⁻ z in B, f b z ∂μ
  rw [← him, lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hA hd hi (f b)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hA] with z hz
  have ht := (metricInChart_change g (c.map_target hz.1) (hb hz)).self_of_nhds
  rw [c.right_inv hz.1] at ht
  have he : chartVolumeDensity (metricInChart g a z) =
      |(fderiv ℝ F z).det| * chartVolumeDensity (metricInChart g b (F z)) :=
    density_change _ ht
  unfold f
  rw [he,ENNReal.ofReal_mul (abs_nonneg _)]


/-- The chart formula for volume defines a measure for any field of
bilinear forms. For a smooth Riemannian metric this is the volume
measure required by the heat-slice compactness theorem. -/
theorem riemannianVolume [SecondCountableTopology X] (g : X → Bil E) :
    ∃ σ : Measure X, IsRiemannianVolume σ g :=
  existsVolume g (volume_agree g)
end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource

end
