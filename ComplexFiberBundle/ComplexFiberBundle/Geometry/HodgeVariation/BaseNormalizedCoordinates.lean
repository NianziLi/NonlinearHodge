import ComplexFiberBundle.Geometry.HodgeVariation.FiniteAdjointClasses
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


variable {D : PrincipalJet J}

/-- Smooth representatives for the Beltrami quotient can be chosen
linearly once, independently of the structure group and Higgs field. -/
theorem base_splitting (j : CurveAtlas X ι) :
    ∃ b : BaseTangent j →ₗ[ℂ] baseForms j,
      Function.RightInverse b (baseChanges j).mkQ := by
  obtain ⟨b,hb⟩ := (baseChanges j).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (baseChanges j).mkQ_surjective)
  exact ⟨b,fun x => DFunLike.congr_fun hb x⟩

def normalizedSpace (P : HiggsData J) (b : BaseTangent j →ₗ[ℂ] baseForms j) :
    Submodule ℂ (semiharmonicTriples P) :=
  ((basePart P).comp (fromSemiharmonic P) -
    b.comp ((df P).comp (jointClass P))).ker

theorem normalized_iff (b : BaseTangent j →ₗ[ℂ] baseForms j) (s : semiharmonicTriples P) :
    s ∈ normalizedSpace P b ↔ s.val.1 = (b (df P (jointClass P s))).val := by
  rw [normalizedSpace,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  exact Subtype.ext_iff

theorem normalized_extension (M : HitchinConnection P D)
    (b : BaseTangent j →ₗ[ℂ] baseForms j) (hb : Function.RightInverse b (baseChanges j).mkQ)
    (x : SemiharmonicTangent M) :
    ∃ s ∈ normalizedSpace P b, jointClass P s = sliceCoordinates M x := by
  let y := df P (sliceCoordinates M x)
  obtain ⟨m,hm⟩ := (b y).property
  have he : forgetCurve M x = classOf m := by
    apply (baseEquiv j).injective
    rw [← tangentProjection_comparison]
    exact (hb y).symm.trans (congrArg (baseChanges j).mkQ
      (show b y = baseForm m from Subtype.ext hm))
  obtain ⟨a,p,h,hs⟩ := prescribedBeltrami M x m he
  have hq : jointClass P (representative h) = sliceCoordinates M x :=
    congrArg (sliceCoordinates M) hs
  refine ⟨representative h,(normalized_iff b _).mpr ?_,hq⟩
  rw [hq]
  exact hm.symm

/-- A finite-dimensional linear system of normalized representatives
of all joint classes for any choice of base splitting. -/
theorem normalized_coordinates [CompactSpace X] [T2Space X]
    (M : HitchinConnection P D)
    (b : BaseTangent j →ₗ[ℂ] baseForms j) (hb : Function.RightInverse b (baseChanges j).mkQ)
    (hA : AdjointEquation P) :
    ∃ (n : ℕ) (β : (Fin n → ℂ) →ₗ[ℂ] semiharmonicTriples P),
      Function.Bijective ((jointClass P).comp β) ∧
      ∀ h, (β h).val.1 = (b (df P (jointClass P (β h)))).val := by
  let _ : FiniteDimensional ℂ (JointTangent P) := finite_joint_of_adjoint M hA
  have h (y : JointTangent P) : ∃ s ∈ normalizedSpace P b, jointClass P s = y := by
    obtain ⟨s,rfl⟩ := surjective_joint_class hA y
    exact normalized_extension M b hb (tangentClass M s)
  let e := (Module.finBasis ℂ (JointTangent P)).equivFun.symm
  obtain ⟨a,ha⟩ := linear_section (A := ↥(semiharmonicTriples P))
    (B := JointTangent P) (E := Fin (Module.finrank ℂ (JointTangent P)) → ℂ)
    (normalizedSpace P b) (jointClass P) e.toLinearMap
    (fun x => h (e x))
  refine ⟨_,a,?_,fun x => (normalized_iff b _).mp (ha x).1⟩
  have he : (jointClass P).comp a = e.toLinearMap := LinearMap.ext fun x => (ha x).2
  rw [he]
  exact e.bijective

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
