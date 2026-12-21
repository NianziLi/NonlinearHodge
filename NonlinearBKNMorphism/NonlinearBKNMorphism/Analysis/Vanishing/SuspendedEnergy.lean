import NonlinearBKNMorphism.Analysis.Vanishing.ScalarOperatorEnergy
import NonlinearBKNMorphism.Geometry.Correspondence.SuspendedKahler

/-!
# Scalar energy estimates on the Kähler fiber of a suspension

Both squared Hilbert–Schmidt norms are real. Their common volume is
the full top exterior power of the fundamental form. The operator
norm uses the unit ball of the given Hermitian tensor.
-/

noncomputable section
open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Vanishing MeasureTheory
open scoped Manifold ContDiff Topology

universe u

local instance energyReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance energyTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance energyManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

local instance energyMeasurable (Y : ComplexManifold.{u}) : MeasurableSpace Y.model :=
  borel Y.model
local instance energyBorel (Y : ComplexManifold.{u}) : BorelSpace Y.model := ⟨rfl⟩
local instance energySpace (Y : ComplexManifold.{u}) : MeasurableSpace Y.carrier :=
  borel Y.carrier
local instance energyBorelSpace (Y : ComplexManifold.{u}) : BorelSpace Y.carrier := ⟨rfl⟩
namespace NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

variable {Y : ComplexManifold.{u}} {g : Tensor Y} (h : Kahler Y g)

def scalarVolume : Measure Y.carrier := wedgeVolume h.asTwoForm h.hermitian_form

def dfSq (f : Y.carrier → ℂ) : Y.carrier → ℝ :=
  Scalar.square h.asTwoForm h.hermitian_form (D Y.model ℂ f)

def dbarSq (f : Y.carrier → ℂ) : Y.carrier → ℝ :=
  Scalar.square h.asTwoForm h.hermitian_form (fun y => Scalar.barPart (D Y.model ℂ f y))

def opSq (f : Y.carrier → ℂ) : Y.carrier → ℝ :=
  Scalar.operatorSq (baseMetric h.asTwoForm h.hermitian_form) f

theorem scalarMetric_apply (y : Y.carrier) (u v : Y.model) :
    (baseMetric h.asTwoForm h.hermitian_form).form y u v = (g.eval (y,u,v)).re := by
  change (g.eval (y,u,Complex.I • v)).im = _
  rw [h.smul,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add]

theorem scalarVolume_locallyFinite : IsLocallyFiniteMeasure h.scalarVolume :=
  Scalar.local_finite _ h.hermitian_form

theorem scalarVolume_openPos : h.scalarVolume.IsOpenPosMeasure := by
  rw [scalarVolume,wedgeVolume_eq_metric]
  exact (baseMetric _ h.hermitian_form).openPos _ _

variable (f : Y.carrier → ℂ)

theorem opSq_eq (y : Y.carrier) :
    h.opSq f y = sSup ((fun v : Y.model => ‖D Y.model ℂ f y v‖ ^ 2) ''
      {v | (g.eval (y,v,v)).re ≤ 1}) := by
  simp only [opSq,Scalar.operatorSq,h.scalarMetric_apply]

theorem operator_le_df (y : Y.carrier) : h.opSq f y ≤ h.dfSq f y :=
  Scalar.operator_le_df _ h.hermitian_form f y

theorem df_le (y : Y.carrier) (v : Y.model) :
    ‖D Y.model ℂ f y v‖ ^ 2 ≤ (g.eval (y,v,v)).re * h.dfSq f y := by
  rw [← h.scalarMetric_apply]
  exact Scalar.norm_sq_le _ h.hermitian_form y (D Y.model ℂ f y) v

theorem dbar_le (y : Y.carrier) (v : Y.model) :
    ‖Scalar.barPart (D Y.model ℂ f y) v‖ ^ 2 ≤ (g.eval (y,v,v)).re * h.dbarSq f y := by
  rw [← h.scalarMetric_apply]
  exact Scalar.norm_sq_le _ h.hermitian_form y (Scalar.barPart (D Y.model ℂ f y)) v

variable (hf : ContMDiff 𝓘(ℝ,Y.model) 𝓘(ℝ,ℂ) ∞ f)
include hf

theorem continuous_dfSq : Continuous (h.dfSq f) :=
  Scalar.continuous_df _ h.hermitian_form f hf

theorem continuous_dbarSq : Continuous (h.dbarSq f) :=
  Scalar.continuous_dbar _ h.hermitian_form f hf

theorem continuous_opSq : Continuous (h.opSq f) :=
  Scalar.operatorSq_continuous _ _ hf

variable [CompactSpace Y.carrier]

theorem scalar_integrable :
    Integrable (h.dfSq f) h.scalarVolume ∧ Integrable (h.dbarSq f) h.scalarVolume ∧
      Integrable (h.opSq f) h.scalarVolume :=
  ⟨Scalar.integrable_df _ h.hermitian_form f hf, Scalar.integrable_dbar _ h.hermitian_form f hf,
    Scalar.integrable_op _ h.hermitian_form f hf⟩

theorem dbar_energy :
    (∫ y, h.dfSq f y ∂h.scalarVolume) = 2 * ∫ y, h.dbarSq f y ∂h.scalarVolume :=
  Scalar.dbar_energy _ h.hermitian_form f hf h.closedTwo

theorem operator_energy :
    (∫ y, h.opSq f y ∂h.scalarVolume) ≤ 2 * ∫ y, h.dbarSq f y ∂h.scalarVolume :=
  Scalar.operator_energy _ h.hermitian_form f hf h.closedTwo

end NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
