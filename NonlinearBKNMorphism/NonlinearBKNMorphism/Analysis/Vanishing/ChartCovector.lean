import NonlinearBKNMorphism.Analysis.Vanishing.ChartMetricBound

/-!
# Coordinate continuity of a complex-valued real one-form

Continuous chart coefficients give continuous evaluation on the
tangent bundle. This applies to all real one-forms with values in
the complex numbers and in particular to forms of type (0,1).
-/

noncomputable section
open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Vanishing MeasureTheory
open scoped Manifold ContDiff Topology

universe u

local instance covectorReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance covectorTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance covectorManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

local instance covectorMeasurable (Y : ComplexManifold.{u}) : MeasurableSpace Y.model :=
  borel Y.model
local instance covectorBorel (Y : ComplexManifold.{u}) : BorelSpace Y.model := ⟨rfl⟩
local instance covectorSpace (Y : ComplexManifold.{u}) : MeasurableSpace Y.carrier :=
  borel Y.carrier
local instance covectorBorelSpace (Y : ComplexManifold.{u}) : BorelSpace Y.carrier := ⟨rfl⟩

namespace NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

variable {Y : ComplexManifold.{u}} {g : Tensor Y} (h : Kahler Y g)

local instance covectorRealDim : FiniteDimensional ℝ Y.model :=
  Module.Finite.trans (R := ℝ) ℂ Y.model

local notation "nY" => Module.finrank ℂ Y.model
local notation "bY" => realReference Y.model
local notation "τ" => Module.Basis.addHaar (realReference Y.model)
local notation "G" => baseMetric h.asTwoForm h.hermitian_form

local notation "RY" => 𝓘(ℝ,Y.model)
local notation "TS" => TangentBundle 𝓘(ℝ,Y.model) Y.carrier

variable (α : Y.carrier → Y.model →L[ℝ] ℂ)

/-- Pullback to a model domain by a parameterization. -/
def inParameter (p : Y.model → Y.carrier) (z : Y.model) : Y.model →L[ℝ] ℂ :=
  (α (p z)).comp (D Y.model Y.model p z)

/-- Continuity of the coefficient maps in the preferred charts. -/
def ChartContinuous : Prop :=
  ∀ x : Y.carrier, ContinuousOn (inParameter α (chartAt Y.model x).symm)
    (chartAt Y.model x).target

variable (hα : ChartContinuous α)

include hα

theorem covector_eval {T : Type*} [TopologicalSpace T] (p : T → Y.carrier) (v : T → Y.model)
    (t : T) (hp : ContinuousAt (fun z => (⟨p z,v z⟩ : TS)) t) :
    ContinuousAt (fun z => α (p z) (v z)) t := by
  let c := chartAt Y.model (p t)
  have hc : p t ∈ c.source := mem_chart_source _ _
  have hs : ContMDiffAt RY RY ∞ c (p t) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hc)
  have hh := (hs.continuousAt_tangentMap (x₀ := ⟨p t,v t⟩) (by simp)).comp
    (f := fun z => (⟨p z,v z⟩ : TS)) hp
  have hh' := (FiberBundle.continuousAt_totalSpace Y.model _).mp hh
  have hu : ContinuousAt (fun z => c (p z)) t := hh'.1
  have hw : ContinuousAt (fun z => D Y.model Y.model c (p z) (v z)) t := by
    simpa only [trivializationAt_model_space_apply] using! hh'.2
  have ht : ContinuousAt p t := ((FiberBundle.continuousAt_totalSpace Y.model _).mp hp).1
  have ha := ((hα (p t)).continuousAt (c.open_target.mem_nhds (c.map_source hc))).comp
    (f := fun z => c (p z)) hu
  apply (ha.clm_apply hw).congr_of_eventuallyEq
  filter_upwards [ht (c.open_source.mem_nhds hc)] with z hz
  change α (p z) (v z) =
    α (c.symm (c (p z))) (MetricTensor.chartInverse c (p z)
      (D Y.model Y.model c (p z) (v z)))
  rw [c.left_inv hz]
  exact congrArg (α (p z)) (MetricTensor.chartInverse_forward c contMDiffOn_chart
    contMDiffOn_chart_symm _ hz _).symm

theorem continuous_inParameter {p : Y.model → Y.carrier} {U : Set Y.model}
    (ho : IsOpen U) (hp : ContMDiffOn RY RY ∞ p U) :
    ContinuousOn (inParameter α p) U := by
  apply continuousOn_clm_apply.mpr
  intro v z hz
  apply ContinuousAt.continuousWithinAt
  apply covector_eval α hα p (fun x => D Y.model Y.model p x v) z
  have hv : ContinuousAt (fun x : Y.model => (⟨x,v⟩ : TangentBundle RY Y.model)) z := by
    rw [FiberBundle.continuousAt_totalSpace Y.model]
    exact ⟨continuousAt_id,by simpa only [trivializationAt_model_space_apply] using!
      (continuousAt_const (x := z) (y := v))⟩
  exact ((hp.contMDiffAt (ho.mem_nhds hz)).continuousAt_tangentMap
    (x₀ := ⟨z,v⟩) (by simp)).comp (f := fun x : Y.model =>
      (⟨x,v⟩ : TangentBundle RY Y.model)) hv

include h in
theorem covector_bound [CompactSpace Y.carrier] :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Y.carrier, ∀ v : Y.model,
      ‖α y v‖ ^ 2 ≤ C * (g.eval (y,v,v)).re := by
  have hc := Scalar.continuous_square _ h.hermitian_form α fun y p hp =>
    covector_eval α hα id p y hp
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro y v
  rw [← h.scalarMetric_apply, mul_comm]
  have hp : 0 ≤ (G).form y v v := by
    by_cases hz : v = 0
    · simp [hz]
    exact ((G).pos y v hz).le
  exact (Scalar.norm_sq_le _ h.hermitian_form y (α y) v).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((hC y (Set.mem_univ _)).trans (le_max_right _ _))) hp)

end NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
