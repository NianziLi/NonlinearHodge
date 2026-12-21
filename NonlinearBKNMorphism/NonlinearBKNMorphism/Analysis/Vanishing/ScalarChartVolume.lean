import NonlinearBKNMorphism.Analysis.Vanishing.SuspendedEnergy

/-!
# The Kähler volume on compact parts of a chart

The coordinate measure is the Haar measure of the real reference
basis. The change of variables retains the metric density, hence
both comparison constants are uniform over test functions.
-/

noncomputable section
open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Vanishing MeasureTheory
open scoped Manifold ContDiff Topology

universe u

local instance coordinateMeasureReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance coordinateMeasureTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance coordinateMeasureManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

local instance coordinateMeasureMeasurable (Y : ComplexManifold.{u}) : MeasurableSpace Y.model :=
  borel Y.model
local instance coordinateMeasureBorel (Y : ComplexManifold.{u}) : BorelSpace Y.model := ⟨rfl⟩
local instance coordinateMeasureSpace (Y : ComplexManifold.{u}) : MeasurableSpace Y.carrier :=
  borel Y.carrier
local instance coordinateMeasureBorelSpace (Y : ComplexManifold.{u}) : BorelSpace Y.carrier := ⟨rfl⟩

namespace NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

variable {Y : ComplexManifold.{u}} {g : Tensor Y} (h : Kahler Y g)

local instance chartVolumeRealDim : FiniteDimensional ℝ Y.model :=
  Module.Finite.trans (R := ℝ) ℂ Y.model

local notation "nY" => Module.finrank ℂ Y.model
local notation "bY" => realReference Y.model
local notation "τ" => Module.Basis.addHaar (realReference Y.model)
local notation "G" => baseMetric h.asTwoForm h.hermitian_form

variable (x : Y.carrier)
local notation "c" => chartAt Y.model x

/-- Positive density of the top power in the chosen chart. -/
def chartWeight (z : Y.model) : ℝ := (G).density bY nY x ((c).symm z)

theorem chartWeight_pos (z : Y.model) (hz : z ∈ (c).target) : 0 < h.chartWeight x z :=
  (G).density_pos bY nY x _ ((c).map_target hz)

theorem continuous_chartWeight : ContinuousOn (h.chartWeight x) (c).target :=
  ((G).density_continuous bY nY x).comp (c).symm.continuousOn (fun _ hz => (c).map_target hz)

variable (K : Set Y.model) (hK : IsCompact K) (hk : K ⊆ (chartAt Y.model x).target)

include hK hk

theorem chartVolume_restrict :
    h.scalarVolume.restrict ((c).symm '' K) =
      Measure.map (c).symm (((τ).withDensity (fun z => ENNReal.ofReal (h.chartWeight x z))).restrict K) := by
  have hi := hK.image_of_continuousOn ((c).symm.continuousOn.mono hk)
  have hi' : (c).symm '' K ⊆ (c).source := Set.image_subset_iff.mpr fun _ hz => (c).map_target (hk hz)
  have he : (c).symm ⁻¹' ((c).symm '' K) ∩ (c).target = K := by
    ext z
    constructor
    · rintro ⟨⟨w,hw,hwz⟩,hz⟩
      exact ((c).symm.injOn (hk hw) hz hwz) ▸ hw
    · exact fun hz => ⟨⟨z,hz,rfl⟩,hk hz⟩
  let m := (τ).withDensity (fun z => ENNReal.ofReal (h.chartWeight x z))
  have hm : AEMeasurable (c).symm (m.restrict (c).target) :=
    (c).symm.continuousOn.aemeasurable (c).open_target.measurableSet
  rw [scalarVolume, wedgeVolume_eq_metric, MetricTensor.volume_basis _ _ _ bY,
    ← Measure.restrict_restrict_of_subset hi', MetricTensor.restrict_volume]
  change (Measure.map (c).symm (m.restrict (c).target)).restrict ((c).symm '' K) = _
  rw [Measure.restrict_map_of_aemeasurable hm hi.measurableSet,
    Measure.restrict_restrict' (c).open_target.measurableSet,he]

theorem chartIntegral (ψ : Y.carrier → ℝ) (hψ : ContinuousOn ψ ((c).symm '' K)) :
    (∫ y in (c).symm '' K, ψ y ∂h.scalarVolume) =
      ∫ z in K, h.chartWeight x z * ψ ((c).symm z) ∂τ := by
  let ρ := fun z => ENNReal.ofReal (h.chartWeight x z)
  have hc := (c).symm.continuousOn.mono hk
  have hm : AEMeasurable (c).symm (((τ).withDensity ρ).restrict K) :=
    hc.aemeasurable hK.measurableSet
  have hs := hψ.aestronglyMeasurable (μ := h.scalarVolume)
    (hK.image_of_continuousOn hc).measurableSet
  have hr : AEMeasurable ρ ((τ).restrict K) :=
    (ENNReal.continuous_ofReal.comp_continuousOn ((h.continuous_chartWeight x).mono hk))
      |>.aemeasurable hK.measurableSet
  rw [h.chartVolume_restrict x K hK hk] at hs ⊢
  rw [integral_map hm hs, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hr
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hK.measurableSet]
  apply setIntegral_congr_fun hK.measurableSet
  intro z hz
  exact congrArg (· * ψ ((c).symm z)) (ENNReal.toReal_ofReal (h.chartWeight_pos x z (hk hz)).le)

/-- Both local comparison bounds use a common positive constant. -/
theorem chartIntegral_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ : Y.carrier → ℝ, ContinuousOn ψ ((c).symm '' K) →
      (∀ y ∈ (c).symm '' K, 0 ≤ ψ y) →
      (∫ z in K, ψ ((c).symm z) ∂τ) ≤ C * ∫ y in (c).symm '' K, ψ y ∂h.scalarVolume ∧
      (∫ y in (c).symm '' K, ψ y ∂h.scalarVolume) ≤ C * ∫ z in K, ψ ((c).symm z) ∂τ := by
  have hr := (h.continuous_chartWeight x).mono hk
  have hp (z : Y.model) (hz : z ∈ K) := h.chartWeight_pos x z (hk hz)
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn hr
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn (hr.inv₀ (fun z hz => (hp z hz).ne'))
  let C := max 1 (max a b)
  refine ⟨C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro ψ hψ hψ₀
  have hc : ContinuousOn (fun z => ψ ((c).symm z)) K :=
    hψ.comp ((c).symm.continuousOn.mono hk) (Set.mapsTo_image _ _)
  have hp' (z : Y.model) (hz : z ∈ K) := hψ₀ ((c).symm z) ⟨z,hz,rfl⟩
  have hi := hc.integrableOn_compact (μ := τ) hK
  have hj := (hr.mul hc).integrableOn_compact (μ := τ) hK
  rw [h.chartIntegral x K hK hk ψ hψ,← integral_const_mul, ← integral_const_mul]
  constructor
  · apply integral_mono_ae hi (hj.const_mul C)
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have h₁ : (h.chartWeight x z)⁻¹ ≤ C :=
      (le_abs_self _).trans ((hb z hz).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    have h₂ : 1 ≤ C * h.chartWeight x z :=
      (div_le_iff₀ (hp z hz)).mp (by rwa [one_div])
    rw [Pi.mul_apply,← mul_assoc]
    exact le_mul_of_one_le_left (hp' z hz) h₂
  · apply integral_mono_ae hj (hi.const_mul C)
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((ha z hz).trans
      ((le_max_left _ _).trans (le_max_right _ _)))) (hp' z hz)

end NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
