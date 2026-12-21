import NonlinearBKNMorphism.Analysis.Vanishing.ScalarOperator
import NonlinearBKNMorphism.Analysis.Vanishing.ScalarStokes

/-!
# Integrated bound in the intrinsic operator norm

The metric supremum is continuous by local trivialization. Bessel's
estimate in a real orthonormal frame reduces the integral bound to
the scalar energy identity.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Scalar

open Bochner MetricTensor Coupling.Global MeasureTheory
open scoped Manifold ContDiff ComplexConjugate Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance scalarOpEnergySmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance scalarOpEnergyRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B


theorem operator_le_df (f : S → ℂ) (s : S) :
    operatorSq (baseMetric Ω hΩ) f s ≤ square Ω hΩ (D B ℂ f) s := by
  have hh := square_nonneg Ω hΩ (D B ℂ f) s
  refine operatorSq_le _ _ _ ?_ hh
  intro v hv
  exact (norm_sq_le Ω hΩ s (D B ℂ f s) v).trans (mul_le_of_le_one_left hh hv)


variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [CompactSpace S]

local notation "vol" => wedgeVolume Ω hΩ

variable (f : S → ℂ) (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℂ) ∞ f)


include hf

theorem integrable_op : Integrable (operatorSq (baseMetric Ω hΩ) f) vol := by
  have := local_finite Ω hΩ
  exact (operatorSq_continuous _ _ hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable [T2Space S]

theorem operator_energy (hd : Subfibrations.ClosedTwo Ω) :
    (∫ s, operatorSq (baseMetric Ω hΩ) f s ∂vol) ≤
      2 * ∫ s, square Ω hΩ (fun y => barPart (D B ℂ f y)) s ∂vol :=
  (integral_mono (integrable_op Ω hΩ f hf) (integrable_df Ω hΩ f hf)
    (operator_le_df Ω hΩ f)).trans_eq (dbar_energy Ω hΩ f hf hd)

end NonlinearBKNMorphism.Vanishing.Scalar
