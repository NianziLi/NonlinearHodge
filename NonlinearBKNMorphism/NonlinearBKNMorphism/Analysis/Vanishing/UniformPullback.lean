import NonlinearBKNMorphism.Analysis.Vanishing.LocalPullback

/-!
# Uniform integral estimates for pullbacks on compact coordinate sets

One constant works for every holomorphic self-map smoothly homotopic
to the identity. The proof combines the trace integral with the two
compact chart bounds and also gives a squared-norm estimate.
-/

noncomputable section
open NonlinearBKNMorphism NonlinearHodge.PaperGeometry
open NonlinearBKNMorphism.Bochner NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Vanishing MeasureTheory
open scoped Manifold ContDiff Topology

universe u

local instance uniformLocalReal (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance uniformLocalTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance uniformLocalManifold (Y : ComplexManifold.{u}) :
    IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier := Subfibrations.realAtlasOfComplex _ _

local instance uniformLocalMeasurable (Y : ComplexManifold.{u}) : MeasurableSpace Y.model :=
  borel Y.model
local instance uniformLocalBorel (Y : ComplexManifold.{u}) : BorelSpace Y.model := ⟨rfl⟩
local instance uniformLocalSpace (Y : ComplexManifold.{u}) : MeasurableSpace Y.carrier :=
  borel Y.carrier
local instance uniformLocalBorelSpace (Y : ComplexManifold.{u}) : BorelSpace Y.carrier := ⟨rfl⟩

namespace NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler

variable {Y : ComplexManifold.{u}} {g : Tensor Y} (h : Kahler Y g)

local instance uniformLocalRealDim : FiniteDimensional ℝ Y.model :=
  Module.Finite.trans (R := ℝ) ℂ Y.model

local notation "nY" => Module.finrank ℂ Y.model
local notation "τ" => Module.Basis.addHaar (realReference Y.model)
local notation "G" => baseMetric h.asTwoForm h.hermitian_form

local notation "RY" => 𝓘(ℝ,Y.model)
local notation "TS" => TangentBundle 𝓘(ℝ,Y.model) Y.carrier

variable (α : Y.carrier → Y.model →L[ℝ] ℂ)
    (hα : ChartContinuous α)
local notation "IY" => 𝓘(ℂ,Y.model)


variable [CompactSpace Y.carrier]

include h hα

section Chart

variable (x : Y.carrier) (K : Set Y.model) (hK : IsCompact K)
    (hk : K ⊆ (chartAt Y.model x).target)

include hK hk

local notation "c" => chartAt Y.model x

theorem coordinatePull_L2 :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Y.carrier → Y.carrier, MDifferentiable IY IY F →
      ∀ H : ℝ × Y.carrier → Y.carrier, ContMDiff (𝓘(ℝ,ℝ).prod RY) RY ∞ H →
        (∀ y, H (0,y) = y) → (∀ y, H (1,y) = F y) →
        (∫ z in K, ‖coordinatePull α F x z‖ ^ 2 ∂τ) ≤ C := by
  obtain ⟨A,hA,hA'⟩ := h.coordinatePull_le_trace α hα x K hK hk
  obtain ⟨B,hB,hB'⟩ := h.chartIntegral_comparison x K hK hk
  let M := h.scalarVolume.real Set.univ * (nY : ℝ)
  refine ⟨max 1 (A * (B * M)),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro F hF H hH h₀ h₁
  have hs := Subfibrations.smooth_of_complex (Subfibrations.holomorphic_smooth hF)
  have hc := h.continuous_pullTrace F hs
  have ht := (hB' (h.pullTrace F) hc.continuousOn (fun y _ => h.pullTrace_nonneg F hF y)).1
  have hu : (∫ y in (c).symm '' K, h.pullTrace F y ∂h.scalarVolume) ≤ M :=
    (setIntegral_le_integral (h.integrable_pullTrace F hs)
      (Filter.Eventually.of_forall (h.pullTrace_nonneg F hF))).trans_eq
        (h.pullTrace_mass F H hH h₀ h₁)
  have hp := ContinuousOn.norm (f := coordinatePull α F x)
    ((continuous_coordinatePull α hα F hF x).mono hk)
  have hi := (hp.pow 2).integrableOn_compact (μ := τ) hK
  have hj := (hc.comp_continuousOn ((c).symm.continuousOn.mono hk)).integrableOn_compact
    (μ := τ) hK
  refine le_trans (integral_mono_ae hi (hj.const_mul A) ?_) ?_
  · filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hA' F hF z hz
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left
      (ht.trans (mul_le_mul_of_nonneg_left hu hB.le)) hA.le).trans (le_max_right _ _)

theorem coordinatePull_L1 :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Y.carrier → Y.carrier, MDifferentiable IY IY F →
      ∀ H : ℝ × Y.carrier → Y.carrier, ContMDiff (𝓘(ℝ,ℝ).prod RY) RY ∞ H →
        (∀ y, H (0,y) = y) → (∀ y, H (1,y) = F y) →
        (∫ z in K, ‖coordinatePull α F x z‖ ∂τ) ≤ C := by
  obtain ⟨A,hA,hA'⟩ := h.coordinatePull_L2 α hα x K hK hk
  refine ⟨(τ).real K + A,add_pos_of_nonneg_of_pos measureReal_nonneg hA,?_⟩
  intro F hF H hH h₀ h₁
  have hp := ContinuousOn.norm (f := coordinatePull α F x)
    ((continuous_coordinatePull α hα F hF x).mono hk)
  have hi := hp.integrableOn_compact (μ := τ) hK
  have hj : IntegrableOn (fun z => ‖coordinatePull α F x z‖ ^ 2) K τ :=
    (hp.pow 2).integrableOn_compact hK
  have hc : IntegrableOn (fun _ => (1 : ℝ)) K τ :=
    continuousOn_const.integrableOn_compact hK
  calc
    _ ≤ ∫ z in K, (1 + ‖coordinatePull α F x z‖ ^ 2) ∂τ := by
      apply integral_mono hi (hc.add hj)
      intro z
      dsimp
      nlinarith [sq_nonneg (‖coordinatePull α F x z‖ - 1)]
    _ ≤ _ := by
      rw [integral_add hc hj,setIntegral_const,smul_eq_mul,mul_one]
      exact add_le_add_right (hA' F hF H hH h₀ h₁) _

end Chart

theorem coordinatePull_finite {ι : Type*} [Fintype ι] (x : ι → Y.carrier)
    (K : ι → Set Y.model) (hK : ∀ i, IsCompact (K i))
    (hk : ∀ i, K i ⊆ (chartAt Y.model (x i)).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Y.carrier → Y.carrier, MDifferentiable IY IY F →
      ∀ H : ℝ × Y.carrier → Y.carrier, ContMDiff (𝓘(ℝ,ℝ).prod RY) RY ∞ H →
        (∀ y, H (0,y) = y) → (∀ y, H (1,y) = F y) →
        (∑ i, ∫ z in K i, ‖coordinatePull α F (x i) z‖ ∂τ) ≤ C := by
  choose C _hC hC' using fun i => h.coordinatePull_L1 α hα (x i) (K i) (hK i) (hk i)
  refine ⟨max 1 (∑ i, C i),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro F hF H hH h₀ h₁
  exact (Finset.sum_le_sum fun i _ => hC' i F hF H hH h₀ h₁).trans (le_max_right _ _)

end NonlinearHodge.PaperGeometry.SuspendedMetric.Kahler
