import ComplexFiberBundle.Geometry.HodgeVariation.RelativeJointDifferential
import ComplexFiberBundle.Geometry.HodgeVariation.HitchinReesFlat
import ComplexFiberBundle.Geometry.HodgeVariation.AdjointJointBasis


noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}

universe u
variable {S : ComplexManifold.{u}} {Drel : HiggsMorphisms.Object S}
  {x : Drel.total.carrier} {M : HitchinConnection P D}



open SmoothKernel
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
variable [T2Space X] [CompactSpace X]

/-- Differentiation of the type decomposition in the Rees family
before passage to classes. -/
def residueForm (P : HiggsData J) : baseForms j →ₗ[ℂ] cycles P.H where
  toFun u := thetaCycle P.H u.property.choose
  map_add' u v := by
    apply Subtype.ext
    apply Prod.ext
    · funext i z
      change higgsFactor • ((u+v).property.choose.v i z • P.H.a i z) =
        higgsFactor • (u.property.choose.v i z • P.H.a i z) +
        higgsFactor • (v.property.choose.v i z • P.H.a i z)
      rw [← (u+v).property.choose_spec,← u.property.choose_spec,← v.property.choose_spec]
      change higgsFactor • ((u.val i z + v.val i z) • P.H.a i z) = _
      rw [add_smul,smul_add]
    · exact (zero_add _).symm
  map_smul' c u := by
    apply Subtype.ext
    apply Prod.ext
    · funext i z
      change higgsFactor • ((c • u).property.choose.v i z • P.H.a i z) =
        c • (higgsFactor • (u.property.choose.v i z • P.H.a i z))
      rw [← (c • u).property.choose_spec,← u.property.choose_spec]
      change higgsFactor • ((c * u.val i z) • P.H.a i z) = _
      rw [mul_smul,smul_comm higgsFactor c]
    · exact (smul_zero c).symm

def residueMap (P : HiggsData J) : BaseTangent j →ₗ[ℂ] VerticalDeformation P :=
  (gauges P.H).mkQ.comp ((residueForm P).comp (base_splitting j).choose)

omit [T2Space X] [CompactSpace X] in
theorem residueMap_apply (P : HiggsData J) (v : BaseTangent j) :
    residueMap P v = thetaAt P ((baseEquiv j).symm v) := by
  let u := (base_splitting j).choose v
  let m := u.property.choose
  have e : baseForm m = u := Subtype.ext u.property.choose_spec.symm
  have h : baseEquiv j (classOf m) = v := by
    change (baseChanges j).mkQ (baseForm m) = v
    rw [e]
    exact (base_splitting j).choose_spec v
  rw [← (baseEquiv j).eq_symm_apply.mpr h]
  rfl

/-- The vertical slice represents every Dolbeault deformation, including
the residue. This uses surjectivity of the joint harmonic equations. -/
def liftClass (M : HitchinConnection P D) :
    VerticalDeformation P →ₗ[ℂ] LinearMap.ker (tangentProjection M) :=
  let T : VerticalDeformation P →ₗ[ℂ] SemiharmonicTangent M :=
    (fiberMap P).codRestrict (semiharmonicClasses M)
      (fun v => admissible_joint_classes P (fiberMap P v))
  T.codRestrict (LinearMap.ker (tangentProjection M)) (fun v => fiberMap_vertical P v)

namespace Coordinates
variable (d : Coordinates Drel x M)

def ks : S.model →ₗ[ℂ] NativeVertical Drel x :=
  d.vertical.symm.toLinearMap.comp ((liftClass M).comp ((residueMap P).comp d.base))

theorem ks_reading (μ : S.model) :
    sliceCoordinates M (d.total (d.ks μ).val) =
      fiberMap P (thetaAt P ((baseEquiv j).symm (d.base μ))) := by
  rw [d.restrict,← residueMap_apply]
  change sliceCoordinates M (d.vertical (d.vertical.symm _)).val = _
  rw [d.vertical.apply_symm_apply]
  rfl

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
