import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRiemannianCharts
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Matrix.PosDef
open MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal
noncomputable section
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open Hadamard CompactRealFormMetricDescent

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Matrix in the same basis that normalizes the coordinate Haar measure. -/
def metricGram (H : Bil E) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j => H (Module.finBasis ℝ E i) (Module.finBasis ℝ E j)

lemma metricGram_posDef {H : Bil E}
    (hs : ∀ v w, H v w = H w v) (hp : ∀ v, v ≠ 0 → 0 < H v v) :
    (metricGram H).PosDef := by
  let b := Module.finBasis ℝ E
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext ?_) ?_
  · intro i j
    rw [star_trivial]
    exact hs (b j) (b i)
  · intro v hv
    have hne : ∑ i, v i • b i ≠ 0 := by
      intro he
      exact hv (funext (Fintype.linearIndependent_iff.mp b.linearIndependent v he))
    have h := hp _ hne
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul] at h
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, metricGram, Matrix.of_apply]
    simpa only [b, mul_comm, hs] using h

def chartVolumeDensity (H : Bil E) : ℝ := Real.sqrt (metricGram H).det

lemma continuous_chartVolumeDensity : Continuous (chartVolumeDensity (E := E)) := by
  have h : Continuous (metricGram (E := E)) := by
    apply continuous_matrix
    intro i j
    exact (continuous_id.clm_apply (𝕜 := ℝ) (continuous_const (y := Module.finBasis ℝ E i))).clm_apply
      (𝕜 := ℝ) (continuous_const (y := Module.finBasis ℝ E j))
  exact h.matrix_det.sqrt

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace E] [BorelSpace E]

omit [TopologicalSpace X] in
/-- Restrict a product on an open rectangle. Only the time factor needs
to be sigma-finite. -/
private lemma restrict_time_prod (σ : Measure X) {W : Set X} (hW : MeasurableSet W)
    {I : Set ℝ} (hI : MeasurableSet I) :
    (σ.prod volume).restrict (W ×ˢ I) = (σ.restrict W).prod (volume.restrict I) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.prod_apply (hs.inter (hW.prod hI)),
    Measure.prod_apply hs, ← lintegral_indicator hW]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ W
  · rw [Set.indicator_of_mem hx, Measure.restrict_apply' hI]
    congr 1
    ext t
    simp [hx]
  · rw [Set.indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' (s ∩ W ×ˢ I) = ∅ := by ext t; simp [hx]
    rw [he, measure_empty]

variable [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

/-- Spatial Borel-set definition of the Riemannian measure. The
normalizing basis for Lebesgue measure is the basis of the Gram matrix. -/
def IsRiemannianVolume (σ : Measure X) (g : X → Bil E) : Prop :=
  ∀ x : X, ∀ W : Set X, MeasurableSet W → W ⊆ (chartAt E x).source →
    σ W = ∫⁻ y in (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' W,
      ENNReal.ofReal (chartVolumeDensity (metricInChart g x y))
        ∂(Module.finBasis ℝ E).addHaar

variable [BorelSpace X] {σ : Measure X} {g : X → Bil E}

/-- The spatial density relative to chart Lebesgue measure. -/
def volumeDensityInChart (g : X → Bil E) (x : X) (y : E) : ℝ :=
  chartVolumeDensity (metricInChart g x y)

omit [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E] [BorelSpace X] in
lemma positive_volumeDensityInChart (hg : IsSmoothRiemannianMetric E g) (x : X)
    {y : E} (hy : y ∈ (chartAt E x).target) : 0 < volumeDensityInChart g x y := by
  exact Real.sqrt_pos.mpr (metricGram_posDef (H := metricInChart g x y) ((sourceOfMetric hg x).hs y hy)
    (chart_positive hg.2.1 x hy)).det_pos

omit [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E] [BorelSpace X] in
lemma continuousOn_volumeDensityInChart (hg : IsSmoothRiemannianMetric E g) (x : X) :
    ContinuousOn (volumeDensityInChart g x) (chartAt E x).target :=
  continuous_chartVolumeDensity.comp_continuousOn (sourceOfMetric hg x).hg.continuousOn

private lemma map_volumeDensityInChart (hσ : IsRiemannianVolume σ g) (x : X)
    {W : Set X} (hW : IsOpen W) (hsub : W ⊆ (chartAt E x).source) :
    let c := chartAt E x
    let V := c.target ∩ c.symm ⁻¹' W
    let μ := (Module.finBasis ℝ E).addHaar
    let D := fun y => ENNReal.ofReal (volumeDensityInChart g x y)
    ((μ.restrict V).withDensity D).map c.symm = σ.restrict W := by
  intro c V μ D
  have hV : MeasurableSet V := (c.symm.isOpen_inter_preimage hW).measurableSet
  have hm : AEMeasurable c.symm (μ.restrict V) :=
    (c.continuousOn_symm.mono (show V ⊆ c.target from fun _ hy => hy.1)).aemeasurable hV
  ext s hs
  rw [Measure.map_apply_of_aemeasurable (hm.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    Measure.restrict_apply hs, hσ x _ (hs.inter hW.measurableSet)
      (fun _ hz => hsub hz.2), ← restrict_withDensity hV, Measure.restrict_apply' hV,
    withDensity_apply']
  have he : c.symm ⁻¹' s ∩ V = c.target ∩ c.symm ⁻¹' (s ∩ W) := by
    ext y
    exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  rw [he]
  rfl

/-- Passing from a weighted spatial pushforward to its product with time,
including the pullback of an arbitrary integrable function. -/
private lemma weighted_prod_change {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {τ : Measure ℝ} [SFinite τ]
    {e : A → B} {r : A → ℝ} (he : AEMeasurable e μ) (hr : AEMeasurable r μ)
    (hp : ∀ x, 0 ≤ r x) (hm : (μ.withDensity (fun x => ENNReal.ofReal (r x))).map e = ν)
    {f : B × ℝ → ℝ} (hf : Integrable f (ν.prod τ)) :
    Integrable (fun p : A × ℝ => r p.1 * f (e p.1,p.2)) (μ.prod τ) ∧
      (∫ p : A × ℝ, r p.1 * f (e p.1,p.2) ∂μ.prod τ) =
        ∫ p, f p ∂ν.prod τ := by
  let D := fun x => ENNReal.ofReal (r x)
  let L := Prod.map e (id : ℝ → ℝ)
  let M := (μ.prod τ).withDensity (fun z => D z.1)
  have he' : AEMeasurable e (μ.withDensity D) :=
    he.mono_ac (withDensity_absolutelyContinuous _ _)
  have hid : AEMeasurable (id : ℝ → ℝ) τ := measurable_id.aemeasurable
  have hd : AEMeasurable D μ := hr.ennreal_ofReal
  have hL : AEMeasurable L M := by
    dsimp only [M]
    rw [← prod_withDensity_left₀ hd]
    exact he'.prodMap hid
  have hM : M.map L = ν.prod τ := by
    dsimp only [M,L]
    rw [← prod_withDensity_left₀ hd, ← Measure.map_prod_map_of_aemeasurable _ _ he' hid,
      hm, Measure.map_id]
  have hfin : ∀ᵐ (z : A × ℝ) ∂μ.prod τ, D z.1 < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hL' (z : A × ℝ) : L z = (e z.1,z.2) := by cases z; rfl
  rw [← hM] at hf ⊢
  constructor
  · have h := (integrable_withDensity_iff_integrable_smul₀' hd.comp_fst hfin).mp
      (hf.comp_aemeasurable hL)
    simpa only [D, ENNReal.toReal_ofReal (hp _), smul_eq_mul, Function.comp_apply, hL'] using h
  · rw [integral_map hL hf.aestronglyMeasurable]
    dsimp only [M]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hd.comp_fst hfin]
    simp only [D, ENNReal.toReal_ofReal (hp _), smul_eq_mul, hL']

/-- The chart change of variables for a cylinder. The time interval
does not enter the definition of Riemannian volume. -/
theorem IsRiemannianVolume.cylinder (hσ : IsRiemannianVolume σ g)
    (hg : IsSmoothRiemannianMetric E g) (x : X)
    {W : Set X} (hW : IsOpen W) (hsub : W ⊆ (chartAt E x).source)
    {I : Set ℝ} (hI : MeasurableSet I)
    {f : X × ℝ → ℝ} (hf : IntegrableOn f (W ×ˢ I) (σ.prod volume)) :
    let c := chartAt E x
    let V := c.target ∩ c.symm ⁻¹' W
    let μ := (Module.finBasis ℝ E).addHaar.prod (volume : Measure ℝ)
    let F := fun p : E × ℝ => volumeDensityInChart g x p.1 * f (c.symm p.1,p.2)
    IntegrableOn F (V ×ˢ I) μ ∧
      (∫ p in V ×ˢ I, F p ∂μ) = ∫ p in W ×ˢ I, f p ∂(σ.prod volume) := by
  intro c V μ F
  have hV : MeasurableSet V := (c.symm.isOpen_inter_preimage hW).measurableSet
  have hinc : V ⊆ c.target := fun _ hy => hy.1
  unfold IntegrableOn at hf ⊢
  dsimp only [μ]
  rw [restrict_time_prod σ hW.measurableSet hI] at hf ⊢
  rw [restrict_time_prod _ hV hI]
  exact weighted_prod_change (μ := (Module.finBasis ℝ E).addHaar.restrict V)
    (ν := σ.restrict W) (τ := volume.restrict I) (e := c.symm)
    (r := volumeDensityInChart g x) (f := f) ((c.continuousOn_symm.mono hinc).aemeasurable hV)
    (((continuousOn_volumeDensityInChart hg x).mono hinc).aemeasurable hV)
    (fun y => Real.sqrt_nonneg _) (map_volumeDensityInChart hσ x hW hsub) hf

/-- The local source geometry and spacetime integral formula, both
constructed from the same global metric and its spatial volume. -/
def volumeChartOfMetric (hg : IsSmoothRiemannianMetric E g)
    (hσ : IsRiemannianVolume σ g) (x : X) :
    VolumeChart X E (Fin (Module.finrank ℝ E)) σ x where
  c := chartAt E x
  center := mem_chart_source E x
  S := sourceOfMetric hg x
  coord := rfl
  μ := (Module.finBasis ℝ E).addHaar.prod volume
  haar := inferInstance
  ρ := volumeDensityInChart g x
  pos := fun _ hy => positive_volumeDensityInChart hg x hy
  vol := continuousOn_volumeDensityInChart hg x
  formula := fun _ hW hsub _ hf => hσ.cylinder hg x hW hsub measurableSet_Ioo hf
end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
