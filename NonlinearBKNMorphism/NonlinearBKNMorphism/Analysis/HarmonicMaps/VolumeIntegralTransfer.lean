import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatVolumeCharts

open MeasureTheory TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow.Parabolic Hadamard CompactRealFormMetricDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    {g : X → Bil E} {ν : Measure X}

/-- The restricted volume in forward coordinates is weighted Haar measure. -/
theorem mapVolumeInChart (hν : IsRiemannianVolume ν g) (x : X) :
    let c := chartAt E x
    let μ := (Module.finBasis ℝ E).addHaar
    (ν.restrict c.source).map c = (μ.restrict c.target).withDensity
      (fun z => ENNReal.ofReal (volumeDensityInChart g x z)) := by
  classical
  intro c μ
  have hs := c.open_source.measurableSet
  have ht := c.open_target.measurableSet
  ext W hW
  have hm : MeasurableSet (c ⁻¹' W ∩ c.source) := by
    have hm' : Measurable (c.source.piecewise c (fun _ => (0 : E))) :=
      c.continuousOn.measurable_piecewise continuousOn_const hs
    have he : c ⁻¹' W ∩ c.source =
        (c.source.piecewise c (fun _ => (0 : E))) ⁻¹' W ∩ c.source := by
      ext a
      by_cases ha : a ∈ c.source <;> simp [ha]
    rw [he]
    exact (hW.preimage hm').inter hs
  have he : c.target ∩ c.symm ⁻¹' (c ⁻¹' W ∩ c.source) = W ∩ c.target := by
    ext z
    by_cases hz : z ∈ c.target
    · simp [hz,c.right_inv hz,c.map_target hz]
    · simp [hz]
  rw [Measure.map_apply_of_aemeasurable (c.continuousOn.aemeasurable hs) hW,
    Measure.restrict_apply' hs,hν x _ hm inter_subset_right,
    withDensity_apply _ hW,Measure.restrict_restrict hW,he]
  rfl

/-- Integrability of the weighted coordinate representative implies global
integrability and the volume formula, without assuming measurability of f. -/
theorem volumeIntegralTransfer (hg : IsSmoothRiemannianMetric E g)
    (hν : IsRiemannianVolume ν g) (x : X) (f : X → ℝ) (v : E → ℝ)
    (hf : ∀ y, y ∉ (chartAt E x).source → f y = 0)
    (hv : ∀ z, z ∉ (chartAt E x).target → v z = 0)
    (he : ∀ z ∈ (chartAt E x).target,
      v z = volumeDensityInChart g x z * f ((chartAt E x).symm z))
    (hi : Integrable v (Module.finBasis ℝ E).addHaar) :
    Integrable f ν ∧ (∫ y, f y ∂ν) = ∫ z, v z ∂(Module.finBasis ℝ E).addHaar := by
  let c := chartAt E x
  let μ := (Module.finBasis ℝ E).addHaar
  let D := fun z => ENNReal.ofReal (volumeDensityInChart g x z)
  let F := f ∘ c.symm
  have hs := c.open_source.measurableSet
  have ht := c.open_target.measurableSet
  have hc : AEMeasurable c (ν.restrict c.source) := c.continuousOn.aemeasurable hs
  have hd : AEMeasurable D (μ.restrict c.target) :=
    ((continuousOn_volumeDensityInChart hg x).aemeasurable ht).ennreal_ofReal
  have hfin : ∀ᵐ z ∂μ.restrict c.target, D z < ⊤ := Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top
  have hrep : v =ᵐ[μ.restrict c.target] (fun z => (D z).toReal • F z) := by
    filter_upwards [ae_restrict_mem ht] with z hz
    simp only [D,F,ENNReal.toReal_ofReal (positive_volumeDensityInChart hg x hz).le,
      Function.comp_apply,smul_eq_mul]
    exact he z hz
  have hpush : (ν.restrict c.source).map c = (μ.restrict c.target).withDensity D :=
    mapVolumeInChart hν x
  have hF : Integrable F ((ν.restrict c.source).map c) := by
    rw [hpush,integrable_withDensity_iff_integrable_smul₀' hd hfin]
    exact hi.integrableOn.congr hrep
  have hback : f =ᵐ[ν.restrict c.source] (fun y => F (c y)) := by
    filter_upwards [ae_restrict_mem hs] with y hy
    simp only [F,Function.comp_apply,c.left_inv hy]
  have hfi : IntegrableOn f c.source ν := (hF.comp_aemeasurable hc).congr hback.symm
  refine ⟨hfi.integrable_of_forall_notMem_eq_zero hf,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hv,integral_congr_ae hback,
    ← integral_map hc hF.aestronglyMeasurable,hpush,
    integral_withDensity_eq_integral_toReal_smul₀ hd hfin]
  exact integral_congr_ae hrep.symm

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
