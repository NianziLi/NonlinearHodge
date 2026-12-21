import NonlinearBKNMorphism.Analysis.Vanishing.HermitianEstimate
import NonlinearBKNMorphism.Analysis.Vanishing.PullbackTrace

/-!
# Pullback trace of a holomorphic endomorphism

Complex linearity changes the contraction of the pullback into
a sum of squared lengths in the target Hermitian metric. The
same trace controls all real tangent directions.
-/

noncomputable section
open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Vanishing MeasureTheory
open scoped Manifold ContDiff Topology

universe u

local instance holomorphicTraceReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance holomorphicTraceTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance holomorphicTraceManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

local instance holomorphicTraceMeasurable (Y : ComplexManifold.{u}) : MeasurableSpace Y.model :=
  borel Y.model
local instance holomorphicTraceBorel (Y : ComplexManifold.{u}) : BorelSpace Y.model := ⟨rfl⟩
local instance holomorphicTraceSpace (Y : ComplexManifold.{u}) : MeasurableSpace Y.carrier :=
  borel Y.carrier
local instance holomorphicTraceBorelSpace (Y : ComplexManifold.{u}) : BorelSpace Y.carrier := ⟨rfl⟩

namespace NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

variable {Y : ComplexManifold.{u}} {g : Tensor Y} (h : Kahler Y g)

local notation "RY" => 𝓘(ℝ,Y.model)
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "nY" => Module.finrank ℂ Y.model
local notation "frame" => unitaryFrame h.asTwoForm h.hermitian_form

variable (F : Y.carrier → Y.carrier)
    (hF : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) F)

include hF

theorem holomorphic_D (y : Y.carrier) (u : Y.model) :
    D Y.model Y.model F y u = (show Y.model from mfderiv IY IY F y u) := by
  have hc := hF y
  have hr := ((Subfibrations.smooth_of_complex
    (Subfibrations.holomorphic_smooth hF)) y).mdifferentiableAt (by simp)
  have h' := ((mdifferentiableAt_iff F y).mp hc).2
  rw [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at h'
  let k := (chartAt Y.model (F y)) ∘ F ∘ (chartAt Y.model y).symm
  have hk : DifferentiableAt ℂ k (chartAt Y.model y y) := h'
  unfold D mfderiv
  rw [ite_eq_left hr, ite_eq_left hc, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change fderiv ℝ k (chartAt Y.model y y) u = fderiv ℂ k (chartAt Y.model y y) u
  rw [(hk.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

theorem holomorphic_D_I (y : Y.carrier) (u : Y.model) :
    D Y.model Y.model F y (Complex.I • u) = Complex.I • D Y.model Y.model F y u := by
  rw [holomorphic_D F hF, holomorphic_D F hF]
  exact map_smul (mfderiv IY IY F y) Complex.I u

local notation "df" => D Y.model Y.model F

theorem pullTrace_eq (y : Y.carrier) :
    h.pullTrace F y =
      ∑ i : Fin nY, (g.eval (F y,df y (frame y i),df y (frame y i))).re := by
  unfold pullTrace contraction
  refine Finset.sum_congr rfl fun i _ => ?_
  change val (Subfibrations.pullTwo Y.model F h.asTwoForm) y
    ![frame y i, Complex.I • frame y i] = _
  rw [val_pull, holomorphic_D_I F hF, ← h.scalarMetric_apply]
  rfl

theorem pullTrace_nonneg (y : Y.carrier) : 0 ≤ h.pullTrace F y := by
  rw [h.pullTrace_eq F hF]
  apply Finset.sum_nonneg
  intro i _
  rw [← h.scalarMetric_apply]
  by_cases hz : df y (frame y i) = 0
  · simp [hz]
  exact ((baseMetric _ h.hermitian_form).pos _ _ hz).le

theorem derivative_le_trace (y : Y.carrier) (v : Y.model) :
    (g.eval (F y,df y v,df y v)).re ≤ h.pullTrace F y * (g.eval (y,v,v)).re := by
  rw [h.pullTrace_eq F hF]
  simp only [← h.scalarMetric_apply]
  exact metric_le_trace _ h.hermitian_form y (F y) (df y) (holomorphic_D_I F hF y) v

end NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
