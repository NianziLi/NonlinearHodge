import NonlinearBKNMorphism.Analysis.Vanishing.SuspendedEnergy
import NonlinearBKNMorphism.Cohomology.Sections.HomotopyPullback

/-!
# Total trace of a pullback in the identity homotopy class

The contraction uses one direction per complex dimension. A smooth
homotopy supplies a global primitive for the difference of the two
pullbacks. The identity includes complex dimension zero.
-/

noncomputable section
open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Vanishing MeasureTheory
open scoped Manifold ContDiff Topology

universe u

local instance pullbackTraceReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance pullbackTraceTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance pullbackTraceManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

local instance pullbackTraceMeasurable (Y : ComplexManifold.{u}) : MeasurableSpace Y.model :=
  borel Y.model
local instance pullbackTraceBorel (Y : ComplexManifold.{u}) : BorelSpace Y.model := ⟨rfl⟩
local instance pullbackTraceSpace (Y : ComplexManifold.{u}) : MeasurableSpace Y.carrier :=
  borel Y.carrier
local instance pullbackTraceBorelSpace (Y : ComplexManifold.{u}) : BorelSpace Y.carrier := ⟨rfl⟩

namespace NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

variable {Y : ComplexManifold.{u}} {g : Tensor Y} (h : Kahler Y g)

local notation "RY" => 𝓘(ℝ,Y.model)
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "nY" => Module.finrank ℂ Y.model
local notation "frame" => unitaryFrame h.asTwoForm h.hermitian_form

variable (F : Y.carrier → Y.carrier)

def pullTrace (y : Y.carrier) : ℝ :=
  contraction (frame y)
    (fun v w => val (Subfibrations.pullTwo Y.model F h.asTwoForm) y ![v,w])

theorem pullTrace_id (y : Y.carrier) : h.pullTrace id y = (nY : ℝ) := by
  have he (i : Fin nY) : val (Subfibrations.pullTwo Y.model id h.asTwoForm) y
      ![frame y i, Complex.I • frame y i] = 1 := by
    rw [val_pull]
    simp only [D, mfderiv_id, id_eq]
    have u := unitaryFrame_spec _ h.hermitian_form y (Sum.inl i) (Sum.inl i)
    rw [ite_eq_left rfl] at u
    exact u
  simp [pullTrace,contraction,he]

theorem continuous_pullTrace (hF : ContMDiff RY RY ∞ F) : Continuous (h.pullTrace F) :=
  continuous_two_trace _ h.hermitian_form (Subfibrations.SmoothTwo.pull hF h.smoothTwo)

variable [CompactSpace Y.carrier]

theorem integrable_pullTrace (hF : ContMDiff RY RY ∞ F) :
    Integrable (h.pullTrace F) h.scalarVolume := by
  have := h.scalarVolume_locallyFinite
  exact (h.continuous_pullTrace F hF).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable (H : ℝ × Y.carrier → Y.carrier)
    (hH : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞ H)
    (h₀ : ∀ y, H (0,y) = y) (h₁ : ∀ y, H (1,y) = F y)

include hH h₀ h₁

theorem pullTrace_integral :
    (∫ y, h.pullTrace F y ∂h.scalarVolume) =
      ∫ y, h.pullTrace id y ∂h.scalarVolume := by
  by_cases hn : 0 < nY
  · have hF : ContMDiff RY RY ∞ F := by
      rw [← show (fun y => H (1,y)) = F from funext h₁]
      exact hH.comp (contMDiff_const.prodMk contMDiff_id)
    let : FiniteDimensional ℝ Y.model := Module.Finite.trans (R := ℝ) ℂ Y.model
    have he := Bochner.Homotopy.exact_pullback_sub (B := Y.model) (E := Y.model)
      (u := F) (v := id) hH h.smoothTwo h.closedTwo h₁ h₀
    have hd := twoDegree_eq_of_exact_sub _ h.hermitian_form hn
      (closedPowerOn_of_closed h.smoothTwo h.closedTwo _)
      (Subfibrations.SmoothTwo.pull hF h.smoothTwo)
      (Subfibrations.SmoothTwo.pull (A := Y.model) contMDiff_id h.smoothTwo) he
    rw [twoDegree_eq_integral _ h.hermitian_form hn,
      twoDegree_eq_integral _ h.hermitian_form hn, integral_div, integral_div] at hd
    rw [scalarVolume,wedgeVolume_eq_metric]
    exact (div_left_inj₀ (by positivity : (nY : ℝ) ≠ 0)).mp hd
  have hz : IsEmpty (Fin nY) := Fin.isEmpty_iff.mpr (Nat.eq_zero_of_not_pos hn)
  simp [pullTrace,contraction]

theorem pullTrace_mass :
    (∫ y, h.pullTrace F y ∂h.scalarVolume) =
      h.scalarVolume.real Set.univ * (nY : ℝ) := by
  rw [h.pullTrace_integral F H hH h₀ h₁]
  simp only [h.pullTrace_id,integral_const,smul_eq_mul]

end NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
