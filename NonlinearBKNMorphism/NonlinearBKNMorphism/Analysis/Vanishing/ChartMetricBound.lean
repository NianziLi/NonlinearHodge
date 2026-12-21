import NonlinearBKNMorphism.Analysis.Vanishing.ScalarChartVolume
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts

/-!
# Uniform control of the metric on a compact coordinate set

The coordinate bilinear form is continuous in operator norm because the
model is finite dimensional. This gives a single bound for all vectors
in the model unit sphere without assuming continuity of a unitary frame.
-/

noncomputable section
open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Vanishing MeasureTheory
open scoped Manifold ContDiff Topology

universe u

local instance chartBoundReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance chartBoundTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance chartBoundManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

local instance chartBoundMeasurable (Y : ComplexManifold.{u}) : MeasurableSpace Y.model :=
  borel Y.model
local instance chartBoundBorel (Y : ComplexManifold.{u}) : BorelSpace Y.model := ⟨rfl⟩
local instance chartBoundSpace (Y : ComplexManifold.{u}) : MeasurableSpace Y.carrier :=
  borel Y.carrier
local instance chartBoundBorelSpace (Y : ComplexManifold.{u}) : BorelSpace Y.carrier := ⟨rfl⟩

namespace NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

variable {Y : ComplexManifold.{u}} {g : Tensor Y} (h : Kahler Y g)

local instance chartBoundRealDim : FiniteDimensional ℝ Y.model :=
  Module.Finite.trans (R := ℝ) ℂ Y.model

local notation "nY" => Module.finrank ℂ Y.model
local notation "bY" => realReference Y.model
local notation "τ" => Module.Basis.addHaar (realReference Y.model)
local notation "G" => baseMetric h.asTwoForm h.hermitian_form

variable (x : Y.carrier)
local notation "c" => chartAt Y.model x

/-- The real part of the Kähler metric in the model coordinates of the chart. -/
def chartMetric (y : Y.carrier) : Y.model →L[ℝ] Y.model →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp ((G).chartGram c y))

local notation "TS" => TangentBundle 𝓘(ℝ,Y.model) Y.carrier

theorem continuous_chartMetric : ContinuousOn (h.chartMetric x) (c).source := by
  apply continuousOn_clm_apply.mpr
  intro v
  apply continuousOn_clm_apply.mpr
  intro w y hy
  let T := trivializationAt Y.model (TangentSpace 𝓘(ℝ,Y.model)) x
  have hp (u : Y.model) : ContinuousAt (fun t =>
      (⟨t,MetricTensor.chartInverse c t u⟩ : TS)) y := by
    apply (T.continuousAt_symm_prodMk_left (v := u) hy).congr_of_eventuallyEq
    filter_upwards [(c).open_source.mem_nhds hy] with t ht
    rw [MetricTensor.chartInverse_chartAt x t ht]
    change (⟨t,T.symmL ℝ t u⟩ : TS) = _
    rw [T.symmL_apply (R := ℝ) ht,T.mk_symm ht]
  exact ((G).regular y (fun t => MetricTensor.chartInverse c t v)
    (fun t => MetricTensor.chartInverse c t w) (hp v) (hp w)).continuousWithinAt

local notation "L" => D Y.model Y.model (OpenPartialHomeomorph.symm (chartAt Y.model x))

theorem chartMetric_apply (z : Y.model) (hz : z ∈ (c).target) (v w : Y.model) :
    h.chartMetric x ((c).symm z) v w = (g.eval ((c).symm z, L z v, L z w)).re := by
  rw [← h.scalarMetric_apply]
  change (G).form ((c).symm z) (MetricTensor.chartInverse c ((c).symm z) v)
    (MetricTensor.chartInverse c ((c).symm z) w) = _
  rw [MetricTensor.chartInverse,(c).right_inv hz]

include h in
theorem chartMetric_bound (K : Set Y.model) (hK : IsCompact K) (hk : K ⊆ (c).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ v : Y.model,
      (g.eval ((c).symm z, L z v, L z v)).re ≤ C * ‖v‖ ^ 2 := by
  have hc : ContinuousOn (fun z => h.chartMetric x ((c).symm z)) K :=
    (h.continuous_chartMetric x).comp ((c).symm.continuousOn.mono hk)
      (fun _ hz => (c).map_target (hk hz))
  have hc' : ContinuousOn (fun z => ‖h.chartMetric x ((c).symm z)‖) K := by
    exact ContinuousOn.norm (f := fun z => h.chartMetric x ((c).symm z)) hc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc'
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z hz v
  rw [← h.chartMetric_apply x z (hk hz),sq,← mul_assoc]
  let A := h.chartMetric x ((c).symm z)
  have hA : ‖A‖ ≤ max 1 C := (le_abs_self _).trans ((hC z hz).trans (le_max_right _ _))
  exact (le_abs_self _).trans (((A v).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((A.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg v))) (norm_nonneg v)))

end NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
