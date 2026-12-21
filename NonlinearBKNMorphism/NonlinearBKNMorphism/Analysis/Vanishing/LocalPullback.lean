import NonlinearBKNMorphism.Analysis.Vanishing.ChartCovector
import NonlinearBKNMorphism.Analysis.Vanishing.HolomorphicTrace

/-!
# Coordinate norm of a pulled-back covector

For all holomorphic self-maps the squared norm on a fixed compact
coordinate set is dominated by a common multiple of the pullback
trace. The form need only have continuous chart coefficients.
-/

noncomputable section
open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Vanishing MeasureTheory
open scoped Manifold ContDiff Topology

universe u

local instance coordinatePullReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance coordinatePullTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance coordinatePullManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

local instance coordinatePullMeasurable (Y : ComplexManifold.{u}) : MeasurableSpace Y.model :=
  borel Y.model
local instance coordinatePullBorel (Y : ComplexManifold.{u}) : BorelSpace Y.model := ⟨rfl⟩
local instance coordinatePullSpace (Y : ComplexManifold.{u}) : MeasurableSpace Y.carrier :=
  borel Y.carrier
local instance coordinatePullBorelSpace (Y : ComplexManifold.{u}) : BorelSpace Y.carrier := ⟨rfl⟩

namespace NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

variable {Y : ComplexManifold.{u}} {g : Tensor Y} (h : Kahler Y g)

local instance coordinatePullRealDim : FiniteDimensional ℝ Y.model :=
  Module.Finite.trans (R := ℝ) ℂ Y.model

local notation "nY" => Module.finrank ℂ Y.model
local notation "τ" => Module.Basis.addHaar (realReference Y.model)
local notation "G" => baseMetric h.asTwoForm h.hermitian_form

local notation "RY" => 𝓘(ℝ,Y.model)
local notation "TS" => TangentBundle 𝓘(ℝ,Y.model) Y.carrier

variable (α : Y.carrier → Y.model →L[ℝ] ℂ)
    (hα : ChartContinuous α)
local notation "IY" => 𝓘(ℂ,Y.model)

def coordinatePull (F : Y.carrier → Y.carrier) (x : Y.carrier) (z : Y.model) :
    Y.model →L[ℝ] ℂ :=
  inParameter α (F ∘ (chartAt Y.model x).symm) z

include hα in
theorem continuous_coordinatePull (F : Y.carrier → Y.carrier) (hF : MDifferentiable IY IY F)
    (x : Y.carrier) :
    ContinuousOn (coordinatePull α F x) (chartAt Y.model x).target :=
  continuous_inParameter α hα (chartAt Y.model x).open_target
    ((Subfibrations.smooth_of_complex (Subfibrations.holomorphic_smooth hF)).comp_contMDiffOn
      contMDiffOn_chart_symm)

variable (x : Y.carrier)
local notation "c" => chartAt Y.model x

theorem coordinatePull_apply (F : Y.carrier → Y.carrier) (hF : MDifferentiable IY IY F)
    (z : Y.model) (hz : z ∈ (c).target) (v : Y.model) :
    coordinatePull α F x z v =
      α (F ((c).symm z)) (D Y.model Y.model F ((c).symm z) (D Y.model Y.model (c).symm z v)) := by
  have hp : ContMDiffAt RY RY ∞ (c).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((c).open_target.mem_nhds hz)
  have hf := Subfibrations.smooth_of_complex (Subfibrations.holomorphic_smooth hF)
  unfold coordinatePull inParameter D
  rw [mfderiv_comp z ((hf _).mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))]
  rfl

variable [CompactSpace Y.carrier]

include hα in
theorem coordinatePull_le_trace (K : Set Y.model) (hK : IsCompact K) (hk : K ⊆ (c).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Y.carrier → Y.carrier, MDifferentiable IY IY F →
      ∀ z ∈ K, ‖coordinatePull α F x z‖ ^ 2 ≤ C * h.pullTrace F ((c).symm z) := by
  obtain ⟨A,hA,hA'⟩ := h.covector_bound α hα
  obtain ⟨B,hB,hB'⟩ := h.chartMetric_bound x K hK hk
  refine ⟨A * B,mul_pos hA hB,?_⟩
  intro F hF z hz
  let y := (c).symm z
  have ht := h.pullTrace_nonneg F hF y
  apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg (mul_pos hA hB).le ht)).mp
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro v hv
  rw [coordinatePull_apply α x F hF z (hk hz) v]
  apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg (mul_pos hA hB).le ht)).mpr
  let w := D Y.model Y.model (c).symm z v
  have h₁ : (g.eval (y,w,w)).re ≤ B := by
    simpa only [hv,one_pow,mul_one] using! hB' z hz v
  exact (hA' (F y) (D Y.model Y.model F y w)).trans
    ((mul_le_mul_of_nonneg_left ((h.derivative_le_trace F hF y w).trans
      (mul_le_mul_of_nonneg_left h₁ ht)) hA.le).trans_eq (by ring))

end NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
