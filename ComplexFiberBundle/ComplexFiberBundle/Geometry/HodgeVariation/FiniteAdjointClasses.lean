import ComplexFiberBundle.Geometry.HodgeVariation.FiniteSemiharmonicTangent
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointGaugeReduction
noncomputable section
open Set Filter LieAlgebra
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


variable {D : PrincipalJet J}

/-- The adjoint equation on sections and the compactness argument for
semiharmonic classes give finite dimensionality of all joint classes. -/
theorem finite_joint_of_adjoint [CompactSpace X] [T2Space X] (M : HitchinConnection P D)
    (hA : AdjointEquation P) : FiniteDimensional ℂ (JointTangent P) := by
  let _ : FiniteDimensional ℂ (SemiharmonicTangent M) := finite_semiharmonic M
  apply Module.Finite.of_surjective (sliceCoordinates M)
  intro u
  obtain ⟨s,rfl⟩ := surjective_joint_class hA u
  exact ⟨tangentClass M s,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
