import ComplexFiberBundle.Geometry.HodgeVariation.SignedCharacterDifferential
import ComplexFiberBundle.Geometry.HodgeVariation.HarmonicVerticalKernel
import ComplexFiberBundle.Geometry.HodgeVariation.IntrinsicJointTwist
import ComplexFiberBundle.Geometry.Energy.VerticalMetricPositivity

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


/-- Differential of the marked comparison into the universal joint
moduli. Only the restriction to vertical vectors is an isomorphism. -/
structure Coordinates (Drel : HiggsMorphisms.Object S) (x : Drel.total.carrier)
    (M : HitchinConnection P D) where
  base : S.model →ₗ[ℂ] BaseTangent j
  total : Drel.total.model →ₗ[ℂ] SemiharmonicTangent M
  map_base : ∀ v, tangentProjection M (total v) =
    base (TangentSequence.projection (E := Drel.total.model) (B := S.model) Drel.projection x v)
  vertical : NativeVertical Drel x ≃ₗ[ℂ] LinearMap.ker (tangentProjection M)
  restrict : ∀ v : NativeVertical Drel x, total v.val = (vertical v).val

namespace Coordinates
variable (d : Coordinates Drel x M) (l : NativeLift Drel x)

variable [T2Space X] [CompactSpace X]

def Stationary : Prop := ∀ μ : S.model, signedDifferential M (d.total (l.val μ)) = 0

def KodairaSpencer : Prop :=
  ∀ μ : S.model, sliceCoordinates M (d.total (Drel.theta x μ)) =
    fiberMap P (thetaAt P ((baseEquiv j).symm (d.base μ)))

omit [T2Space X] [CompactSpace X] in
theorem over_lift (μ : S.model) : tangentProjection M (d.total (l.val μ)) = d.base μ := by
  exact (d.map_base (l.val μ)).trans (congrArg d.base (l.property μ))

theorem stationary_unique (hl : d.Stationary l) (q : NativeLift Drel x)
    (hq : d.Stationary q) : q = l := by
  apply Subtype.ext
  apply LinearMap.ext
  intro μ
  have e : d.total (q.val μ) = d.total (l.val μ) := by
    apply signed_pair_injective M
    exact Prod.ext ((d.over_lift q μ).trans (d.over_lift l μ).symm)
      ((hq μ).trans (hl μ).symm)
  let w : NativeVertical Drel x := Splittings.difference l q μ
  have hw : d.vertical w = 0 := by
    apply Subtype.ext
    rw [← d.restrict]
    change d.total (q.val μ - l.val μ) = 0
    erw [map_sub,e,sub_self]
  have hz : w = 0 := d.vertical.injective (hw.trans (map_zero _).symm)
  exact sub_eq_zero.mp (congrArg Subtype.val hz)

def harmonic : NativeVertical Drel x ≃ₗ[ℂ] V P := d.vertical.trans (intoKernel M).symm

theorem harmonic_total (v : NativeVertical Drel x) :
    d.total v.val = (intoKernel M (d.harmonic v)).val :=
  (d.restrict v).trans (congrArg Subtype.val
    ((intoKernel M).apply_symm_apply (d.vertical v)).symm)

theorem test (v : NativeVertical Drel x) (u : V P) :
    d.harmonic v = u ↔ sliceCoordinates M (d.total v.val) = fiberMap P (toClass P u) := by
  rw [d.harmonic_total,← intoKernel_class M u]
  exact ⟨fun h => by rw [h],fun h =>
    (intoKernel M).injective (Subtype.ext ((sliceCoordinates_injective M) h))⟩

omit [T2Space X] [CompactSpace X] in
theorem projected_difference (μ : S.model) :
    d.total (Splittings.difference (nativeHolPart Drel x l) l μ).val =
      (2 : ℝ)⁻¹ • (d.total (l.val μ) + I • d.total (l.val (I • μ))) := by
  change d.total (l.val μ - (nativeHolPart Drel x l).val μ) = _
  apply smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have h (v : Drel.total.model) : d.total ((2:ℝ) • v) = (2:ℝ) • d.total v :=
    (d.total.restrictScalars ℝ).map_smul _ _
  erw [← h,smul_sub,two_nativeHolPart_apply,map_sub,map_sub,h,map_smul d.total I,two_smul]
  abel

theorem dbar (hl : d.Stationary l) (hθ : d.KodairaSpencer) (μ : S.model) :
    d.harmonic (Splittings.difference (nativeHolPart Drel x l) l μ) =
      I • A P (d.harmonic (verticalHiggs Drel x μ)) := by
  obtain ⟨h,hh⟩ := (signed_stationary_rotation M (d.base μ) _ _
    (d.over_lift l μ) ((d.over_lift l (I • μ)).trans (map_smul d.base I μ))
    (hl μ) (hl (I • μ))).1
  let ξ := (baseEquiv j).symm (d.base μ)
  let u := harmonicTheta P ξ h
  obtain ⟨v,hv⟩ := h
  have he : d.harmonic (verticalHiggs Drel x μ) = v := by
    apply (d.test _ _).mpr
    erw [toClass_eq P v]
    have eh : dolClass P (ofPair v) = thetaAt P ξ :=
      (congrArg (verticalEquiv P).symm hv).trans ((verticalEquiv P).symm_apply_apply _)
    erw [eh]
    exact hθ μ
  have hr : ofPair (A P v) = JA u :=
    Subtype.ext (class_of_rotation (reductionPairing P) _ v hv)
  erw [he,d.test,d.projected_difference,map_smul (toClass P) I,toClass_eq P (A P v),hr]
  exact hh

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
