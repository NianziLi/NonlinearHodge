import ComplexFiberBundle.Geometry.HodgeVariation.BaseNormalizedCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeAdjointEquation
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
noncomputable section
open Set Filter LieAlgebra MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}



open LinearizedHodge RotateSemiharmonicLift.HiggsData


variable {D : PrincipalJet J} [CompactSpace X] [T2Space X]

theorem admissible_joint_classes (P : HiggsData J) :
    Function.Surjective (jointClass P) :=
  surjective_joint_class (adjoint_equation P)

theorem finite_joint (M : HitchinConnection P D) : FiniteDimensional ℂ (JointTangent P) :=
  finite_joint_of_adjoint M (adjoint_equation P)

/-- Every splitting of the curve tangent has a compatible linear
family of smooth semiharmonic representatives of *all* joint classes. -/
theorem joint_basis_for (M : HitchinConnection P D)
    (b : BaseTangent j →ₗ[ℂ] baseForms j) (hb : Function.RightInverse b (baseChanges j).mkQ) :
    ∃ (n : ℕ) (β : (Fin n → ℂ) →ₗ[ℂ] semiharmonicTriples P),
      Function.Bijective ((jointClass P).comp β) ∧
      ∀ h, (β h).val.1 = (b (df P (jointClass P (β h)))).val :=
  normalized_coordinates M b hb (adjoint_equation P)

/-- The base splitting, dimension and linear representative system
exist with no assumption beyond the compact Hausdorff curve and
the Hitchin connection on the adjoint frames. -/
theorem joint_basis (M : HitchinConnection P D) :
    FiniteDimensional ℂ (JointTangent P) ∧
    ∃ (b : BaseTangent j →ₗ[ℂ] baseForms j), Function.RightInverse b (baseChanges j).mkQ ∧
    ∃ (n : ℕ) (β : (Fin n → ℂ) →ₗ[ℂ] semiharmonicTriples P),
      Function.Bijective ((jointClass P).comp β) ∧
      ∀ h, (β h).val.1 = (b (df P (jointClass P (β h)))).val := by
  obtain ⟨b,hb⟩ := base_splitting j
  exact ⟨finite_joint M,b,hb,joint_basis_for M b hb⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
