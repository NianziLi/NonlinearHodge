import NonlinearBKNMorphism.Analysis.Vanishing.ScalarEnergy
import NonlinearBKNMorphism.Analysis.Vanishing.ScalarJacobian
import NonlinearBKNMorphism.Cohomology.Sections.ExactDegree
import NonlinearBKNMorphism.Cohomology.Sections.ClosedPowerOfClosed

/-!
# Scalar Dolbeault energy on a compact Hermitian manifold

The difference between the two energies is the trace of the exact
two-form obtained by pulling back the area form on the complex plane.
The volume is the full exterior power, with no factorial division.
-/

noncomputable section
namespace NonlinearBKNMorphism.Vanishing.Scalar

open Bochner MetricTensor Coupling.Global MeasureTheory
open scoped Manifold ContDiff ComplexConjugate Topology

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

local instance scalarStokesSmooth : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance scalarStokesRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S]

local notation "vol" => wedgeVolume Ω hΩ
local notation "fr" => unitaryFrame Ω hΩ

variable (f : S → ℂ) (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℂ) ∞ f)

theorem local_finite : IsLocallyFiniteMeasure vol := by
  rw [wedgeVolume_eq_metric]
  exact (baseMetric Ω hΩ).locallyFinite _ _

variable [CompactSpace S]

include hf

theorem integrable_df : Integrable (square Ω hΩ (D B ℂ f)) vol := by
  have := local_finite Ω hΩ
  exact (continuous_df Ω hΩ f hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integrable_dbar :
    Integrable (square Ω hΩ (fun y => barPart (D B ℂ f y))) vol := by
  have := local_finite Ω hΩ
  exact (continuous_dbar Ω hΩ f hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def jacobianTrace (f : S → ℂ) (s : S) : ℝ :=
  contraction (fr s) (fun v w => val (jacobian B f) s ![v,w])

variable [T2Space S]

theorem integral_jacobian (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1)) :
    (∫ s, jacobianTrace Ω hΩ f s ∂vol) = 0 := by
  by_cases hn : 0 < Module.finrank ℂ B
  · have h := twoDegree_exact Ω hΩ hn hd (jacobian_exact B f hf)
    rw [twoDegree_eq_integral Ω hΩ hn, integral_div] at h
    rw [wedgeVolume_eq_metric]
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  have hz : IsEmpty (Fin (Module.finrank ℂ B)) :=
    Fin.isEmpty_iff.mpr (Nat.eq_zero_of_not_pos hn)
  simp [jacobianTrace,contraction]

theorem dbar_energy_of_closedPower (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1)) :
    (∫ s, square Ω hΩ (D B ℂ f) s ∂vol) =
      2 * ∫ s, square Ω hΩ (fun y => barPart (D B ℂ f y)) s ∂vol := by
  have := local_finite Ω hΩ
  have hJ : Integrable (jacobianTrace Ω hΩ f) vol :=
    (continuous_two_trace Ω hΩ (jacobian_exact B f hf).smooth).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (s : S) :
      square Ω hΩ (D B ℂ f) s =
        2 * square Ω hΩ (fun y => barPart (D B ℂ f y)) s + 2 * jacobianTrace Ω hΩ f s := by
    rw [barPart_square]
    simp only [jacobianTrace,jacobian_apply,sub_add_cancel]
  rw [show square Ω hΩ (D B ℂ f) = fun s =>
        2 * square Ω hΩ (fun y => barPart (D B ℂ f y)) s + 2 * jacobianTrace Ω hΩ f s
      from funext he,integral_add ((integrable_dbar Ω hΩ f hf).const_mul 2) (hJ.const_mul 2),
    integral_const_mul, integral_const_mul, integral_jacobian Ω hΩ f hf hd, mul_zero, add_zero]

theorem dbar_energy (hd : Subfibrations.ClosedTwo Ω) :
    (∫ s, square Ω hΩ (D B ℂ f) s ∂vol) =
      2 * ∫ s, square Ω hΩ (fun y => barPart (D B ℂ f y)) s ∂vol :=
  dbar_energy_of_closedPower Ω hΩ f hf (closedPowerOn_of_closed hΩ.1 hd _)

end NonlinearBKNMorphism.Vanishing.Scalar
