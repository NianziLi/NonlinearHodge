import ComplexFiberBundle.Geometry.Energy.VerticalMetricPositivity

noncomputable section

open Complex LieAlgebra MeasureTheory Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

namespace ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} (P : HiggsData J)

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open HitchinFirstVariation HiggsJets HiggsJets.QuadraticInvariant

variable [T2Space X] [CompactSpace X]

theorem A_class (u : V P) : project (A P u) = (JA (ofPair u)).val :=
  class_of_rotation (reductionPairing P) (ofPair u) u rfl

variable {G Z : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Z] {n : ℕ} {g₀ : GroupFrame G L n}

/-- Vertical forms for the energy and connection calculation. The
metric is computed on harmonic representatives, and the complex
symplectic form is evaluated on their Dolbeault classes. -/
theorem verticalHarmonicMetric (Q : Principal g₀ j Z) {P : HiggsData Q.adjoint}
    {D : PrincipalJet Q.adjoint} (h : HitchinConnection P D) :
    Function.Injective (toClass P) ∧
    (∀ u : V P, toClass P u = dolClass P (ofPair u) ∧
      project (A P u) = (JA (ofPair u)).val ∧
      A P (A P u) = -u ∧ B P (B P u) = -u ∧ C P (C P u) = -u ∧
      A P (B P u) = C P u ∧ B P (A P u) = -C P u ∧ B P u = I • u ∧
      ∀ i z, (A P u).val.1 i z = I • P.dag i z (u.val.2 i z) ∧
        (A P u).val.2 i z = (-I) • P.dag i z (u.val.1 i z)) ∧
    (∀ u : V P, u ≠ 0 → 0 < g P u u) ∧
    ∀ u v : V P,
      (∀ (α : Type*) (U : AtlasPartition j α),
        g P u v = 2 * (atlasIntegral U (coefficient P u v)).re) ∧
      g P u v = g P v u ∧
      g P (A P u) (A P v) = g P u v ∧ g P (B P u) (B P v) = g P u v ∧
      g P (C P u) (C P v) = g P u v ∧
      omegaB (centralPair Q P) (toClass P u) (toClass P v) =
        -(g P (C P u) v : ℂ) - I * (g P (A P u) v : ℂ) := by
  refine ⟨toClass_injective P,?_,fun _ hu => g_pos P h hu,?_⟩
  · intro u
    exact ⟨toClass_eq P u,A_class P u,A_sq P u,B_sq P u,C_sq P u,
      AB P u,BA P u,B_apply P u,A_apply P u⟩
  · intro u v
    exact ⟨fun _ U => g_formula P U u v,g_symm P h u v,g_A P h u v,
      g_B P h u v,g_C P h u v,omegaB_eq Q h u v⟩

end ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
end
