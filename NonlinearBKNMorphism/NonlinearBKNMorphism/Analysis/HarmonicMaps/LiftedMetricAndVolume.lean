import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedSourceMetric
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedSourceVolume
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedSourceTopology
import NonlinearBKNMorphism.Analysis.HarmonicMaps.RiemannianVolumeFinite
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatShiftedControl

noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology Manifold ContDiff ENNReal
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (chartD twoChart)
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.Definition515 (kahler_metric_coordinates)

namespace ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource
open HeatFlow.Parabolic CompactRealFormMetricDescent

universe u

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

section Chart
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

lemma metricInChart_eq (g : X → Bil E) (x : X) {z : E}
    (hz : z ∈ (chartAt E x).target) :
    metricInChart g x z = twoChart g x z := by
  let c := chartAt E x
  have he := (chartChange_hasFDerivAt (c.map_target hz)
    (mem_chart_source E (c.symm z))).fderiv
  rw [c.right_inv hz] at he
  have h : chartD x z = tangentCoordChange 𝓘(ℝ,E) x (c.symm z) (c.symm z) := he
  ext u v
  change g (c.symm z) _ _ = g (c.symm z) (chartD x z u) (chartD x z v)
  rw [h]
  rfl
end Chart

variable {S : ComplexManifold.{u}} {D : Type u} [TopologicalSpace D] {π : D → S.carrier}
  [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]

/-- The base metric is the given Kähler form evaluated on (u,Jv). -/
theorem base_smooth {om : S.carrier → Bil S.model} (hom : IsKahler om) :
    IsSmoothRiemannianMetric S.model (metric (S := S) id om) := by
  obtain ⟨_,hC,_,_,hs,hp⟩ := (kahler_metric_coordinates S om).mp hom
  refine ⟨hs,hp,?_⟩
  intro x c u v
  have hz := c.map_source (mem_chart_source _ _)
  have h : ContDiffAt ℝ ∞ (fun z => twoChart om x z u (Complex.I • v)) (c x) :=
    ((hC _ _ hz).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  apply h.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds hz] with z hzc
  change om (c.symm z) (chartD x z u) (Complex.I • chartD x z v) =
    om (c.symm z) (chartD x z u) (chartD x z (Complex.I • v))
  rw [chartD_complex (S := S) x hzc]

section Sheets
variable (hπ : IsCoveringMap π)
local notation "sheets" => liftedChartedSpace (S := S) hπ.isLocalHomeomorph

omit [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model] in
theorem target_subset :
    letI : ChartedSpace S.model D := sheets
    ∀ d, (chartAt S.model d).target ⊆ (chartAt S.model (π d)).target := by
  let : ChartedSpace S.model D := sheets
  intro d z hz
  have ht := (chartAt S.model (π d)).map_source
    (in_source (S := S) hπ ((chartAt S.model d).map_target hz))
  rwa [← chart_eq (S := S) hπ, (chartAt S.model d).right_inv hz] at ht

theorem metric_in_lifted_chart (om : S.carrier → Bil S.model) :
    letI : ChartedSpace S.model D := sheets
    letI := realManifold (S := S) hπ
    letI : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
    ∀ d z, z ∈ (chartAt S.model d).target →
    metricInChart (metric (S := S) π om) d z =
      metricInChart (metric (S := S) id om) (π d) z := by
  let : ChartedSpace S.model D := sheets
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := realManifold (S := S) hπ
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  intro d z hz
  rw [metricInChart_eq _ _ hz, metricInChart_eq _ _ (target_subset (S := S) hπ d hz)]
  unfold twoChart
  rw [chartD_sheet (S := S) hπ d hz]
  have he : metric (S := S) π om ((chartAt S.model d).symm z) =
      metric (S := S) id om ((chartAt S.model (π d)).symm z) := by
    unfold metric
    rw [chart_symm (S := S) hπ d hz]
    rfl
  rw [he]

local instance : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model

variable [MeasurableSpace S.model] [BorelSpace S.model]
  [MeasurableSpace S.carrier] [BorelSpace S.carrier] [MeasurableSpace D] [BorelSpace D]

/-- A preferred sheet carries the base volume. Taking its pushforward
gives the base volume restricted to its open image. -/
theorem volume_in_lifted_chart (om : S.carrier → Bil S.model) :
    letI : ChartedSpace S.model D := sheets
    letI := realManifold (S := S) hπ
    letI : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
    ∀ {σ : Measure D} {ν : Measure S.carrier},
    IsRiemannianVolume σ (metric (S := S) π om) →
    IsRiemannianVolume ν (metric (S := S) id om) →
    ∀ d : D, let c := chartAt S.model d
             let b := chartAt S.model (π d)
             Measure.map π (σ.restrict c.source) = ν.restrict (b.source ∩ b ⁻¹' c.target) := by
  let : ChartedSpace S.model D := sheets
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := realManifold (S := S) hπ
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  intro σ ν hσ hν d c b
  have hm : Measurable π := hπ.continuous.measurable
  let V := b.source ∩ b ⁻¹' c.target
  have hV : IsOpen V := b.isOpen_inter_preimage c.open_target
  ext W hW
  rw [Measure.map_apply hm hW, Measure.restrict_apply (hm hW), Measure.restrict_apply hW,
    hσ d _ ((hm hW).inter c.open_source.measurableSet) inter_subset_right,
    hν (π d) _ (hW.inter hV.measurableSet) (fun _ h => h.2.1)]
  have he : c.target ∩ c.symm ⁻¹' (π ⁻¹' W ∩ c.source) =
      b.target ∩ b.symm ⁻¹' (W ∩ (b.source ∩ b ⁻¹' c.target)) := by
    ext z
    constructor
    · rintro ⟨hz,hw,_⟩
      have hb := target_subset (S := S) hπ d hz
      change π (c.symm z) ∈ W at hw
      rw [show π (c.symm z) = b.symm z from chart_symm (S := S) hπ d hz] at hw
      exact ⟨hb,hw,b.map_target hb,show b (b.symm z) ∈ c.target by rwa [b.right_inv hb]⟩
    · rintro ⟨hb,hw,_,hz⟩
      change b (b.symm z) ∈ c.target at hz
      rw [b.right_inv hb] at hz
      refine ⟨hz,?_,c.map_target hz⟩
      change π (c.symm z) ∈ W
      rw [show π (c.symm z) = b.symm z from chart_symm (S := S) hπ d hz]
      exact hw
  rw [← he]
  apply lintegral_congr_ae
  have hsub : c.target ∩ c.symm ⁻¹' (π ⁻¹' W ∩ c.source) ⊆ c.target := inter_subset_left
  filter_upwards [(ae_restrict_mem c.open_target.measurableSet).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with z hz
  rw [metric_in_lifted_chart (S := S) hπ om d z hz]

theorem localSheetBound (om : S.carrier → Bil S.model) :
    letI : ChartedSpace S.model D := sheets
    letI := realManifold (S := S) hπ
    letI : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
    ∀ {σ : Measure D} {ν : Measure S.carrier},
    IsRiemannianVolume σ (metric (S := S) π om) →
    IsRiemannianVolume ν (metric (S := S) id om) →
    LocalSheetBound π σ ν := by
  let : ChartedSpace S.model D := sheets
  intro σ ν hσ hν d
  refine ⟨(chartAt S.model d).source, chart_source_mem_nhds S.model d, ?_⟩
  rw [volume_in_lifted_chart (S := S) hπ om hσ hν d]
  exact Measure.restrict_le_self


/-- For a compact Kähler base and a simply connected covering, the
lifted metric and the two Riemannian volumes supply the geometric
hypotheses for the positive-time translation estimates. -/
theorem liftedMetricAndVolume [CompactSpace S.carrier] [SimplyConnectedSpace D]
    {om : S.carrier → Bil S.model} (hom : IsKahler om) :
    letI : ChartedSpace S.model D := sheets
    letI := realManifold (S := S) hπ
    letI : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
    let g := metric (S := S) π om
    let k := metric (S := S) id om
    T2Space D ∧ LocallyCompactSpace D ∧ ConnectedSpace D ∧ SecondCountableTopology D ∧
    (∀ d : D, ∀ᶠ y in 𝓝 d, chartAt S.model d y = chartAt S.model (π d) (π y)) ∧
    (∀ d u v, g d u v = om (π d) u (Complex.I • v)) ∧
    (∀ s u v, k s u v = om s u (Complex.I • v)) ∧
    IsSmoothRiemannianMetric S.model g ∧ IsSmoothRiemannianMetric S.model k ∧
    Measurable π ∧
    ∃ (σ : Measure D) (ν : Measure S.carrier),
      IsRiemannianVolume σ g ∧ IsRiemannianVolume ν k ∧
      SigmaFinite σ ∧ IsFiniteMeasure ν ∧ SFinite σ ∧ SFinite ν ∧
      LocalSheetBound π σ ν ∧
      ∀ d : D, let c := chartAt S.model d
               let b := chartAt S.model (π d)
               Measure.map π (σ.restrict c.source) = ν.restrict (b.source ∩ b ⁻¹' c.target) := by
  let : ChartedSpace S.model D := sheets
  let : IsManifold 𝓘(ℝ,S.model) ∞ D := realManifold (S := S) hπ
  let : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  intro g k
  obtain ⟨ht,hl,hc,hsc⟩ := topology (S := S) hπ
  have hg := metric_smooth (S := S) hπ hom
  have hk := base_smooth (S := S) hom
  obtain ⟨σ,hσ⟩ := riemannianVolume g
  obtain ⟨ν,hν⟩ := riemannianVolume k
  exact ⟨ht,hl,hc,hsc,fun d => Eventually.of_forall (chart_eq (S := S) hπ d),
    fun _ _ _ => rfl,fun _ _ _ => rfl,hg,hk,hπ.continuous.measurable,
    σ,ν,hσ,hν,sigmaFiniteVolume hg hσ,finiteVolume hk hν,sFiniteVolume hg hσ,sFiniteVolume hk hν,
    localSheetBound (S := S) hπ om hσ hν,volume_in_lifted_chart (S := S) hπ om hσ hν⟩

end Sheets

end ComplexFiberBundle.Analysis.HarmonicMaps.LiftedSource

end
