import ComplexFiberBundle.Geometry.HodgeVariation.RelativeKSMap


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

namespace Coordinates
variable (d : Coordinates Drel x M)

def ksMap :
    TangentSpace 𝓘(ℂ,S.model) (Drel.projection x) →L[ℂ] TangentSpace 𝓘(ℂ,Drel.total.model) x :=
  ((NativeVertical Drel x).subtype.comp d.ks).toContinuousLinearMap

omit [T2Space X] [CompactSpace X] in
theorem vertical_faithful {v w : NativeVertical Drel x}
    (h : sliceCoordinates M (d.total v.val) = sliceCoordinates M (d.total w.val)) :
    v = w := by
  apply d.vertical.injective
  apply Subtype.ext
  rw [← d.restrict,← d.restrict]
  exact sliceCoordinates_injective M h

/-- Differentiation in the base direction at fixed Rees connection
and specialization to the special fiber, tested on every marking of
the given base class. -/
def Residue (μ : S.model) (v : NativeVertical Drel x) : Prop :=
  ∀ m : BeltramiRep j, baseEquiv j (classOf m) = d.base μ →
    ∃ p : cycles P.H, IsLimit (hitchinData M m) p ∧
      sliceCoordinates M (d.total v.val) = fiberMap P ((gauges P.H).mkQ p)

theorem residual (μ : S.model) (v : NativeVertical Drel x) :
    d.Residue μ v ↔ v = d.ks μ := by
  constructor
  · intro hr
    obtain ⟨ξ,hξ⟩ := (baseEquiv j).surjective (d.base μ)
    obtain ⟨m,hm⟩ : ∃ m : BeltramiRep j, classOf m = ξ :=
      Quot.inductionOn ξ (fun m => ⟨m,rfl⟩)
    have h := (congrArg (baseEquiv j) hm).trans hξ
    obtain ⟨p,hp,he⟩ := hr m h
    apply d.vertical_faithful
    rw [he,residue_class P (hitchinData M m) hp
      ((baseEquiv j).eq_symm_apply.mpr h),d.ks_reading]
  · rintro rfl m hm
    refine ⟨thetaCycle P.H m,theta_limit (hitchinData M m),?_⟩
    rw [d.ks_reading,← hm,Equiv.symm_apply_apply,thetaAt_class]

theorem any_residue (μ : S.model) (m : BeltramiRep j)
    (hm : baseEquiv j (classOf m) = d.base μ)
    (t : TypeData P.H m) {p : cycles P.H} (hp : IsLimit t p) :
    sliceCoordinates M (d.total (d.ksMap μ)) = fiberMap P ((gauges P.H).mkQ p) := by
  rw [residue_class P t hp ((baseEquiv j).eq_symm_apply.mpr hm)]
  exact d.ks_reading μ

/-- The relative Kodaira-Spencer map is an actual continuous complex
linear map to the total tangent, with vertical image. -/
def IsResidualMap
    (T : TangentSpace 𝓘(ℂ,S.model) (Drel.projection x) →L[ℂ] TangentSpace 𝓘(ℂ,Drel.total.model) x) : Prop :=
  ∀ μ : S.model, ∃ v : NativeVertical Drel x, v.val = T μ ∧ d.Residue μ v

theorem residual_map_iff (T) : d.IsResidualMap T ↔ T = d.ksMap := by
  constructor
  · intro ht
    apply ContinuousLinearMap.ext
    intro μ
    obtain ⟨v,hv,hr⟩ := ht μ
    exact hv.symm.trans (congrArg Subtype.val ((d.residual _ _).mp hr))
  · rintro rfl μ
    exact ⟨d.ks μ,rfl,(d.residual _ _).mpr rfl⟩

theorem unique_residual_map : ∃! T, d.IsResidualMap T :=
  ⟨d.ksMap,(d.residual_map_iff _).mpr rfl,fun T => (d.residual_map_iff T).mp⟩

theorem ks_iff : d.KodairaSpencer ↔ d.IsResidualMap (Drel.theta x) := by
  rw [d.residual_map_iff]
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro μ
    exact congrArg Subtype.val
      (d.vertical_faithful (v := verticalHiggs Drel x μ) ((h μ).trans (d.ks_reading μ).symm))
  · intro he μ
    rw [he]
    exact d.ks_reading μ

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
