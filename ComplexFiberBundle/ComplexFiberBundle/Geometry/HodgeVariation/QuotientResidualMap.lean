import ComplexFiberBundle.Geometry.HodgeVariation.RelativeKSResidualMap
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeLeviLift
import ComplexFiberBundle.Geometry.HodgeVariation.GaussManinVelocity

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

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}


variable {t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}


namespace ProductGerm

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)


variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {M₀ : HitchinConnection P D₀}



/-- A tangent comparison in the actual quotient chart. The base
projection is the first differential of the marked product coordinates.
The map into the joint moduli need only be an isomorphism on fibers. -/
structure JointReading (k : ProductGerm H (flatProduct N L).product C a B b r)
    (M₀ : HitchinConnection P D₀) where
  π : (Coord C.D.dim) →ₗ[ℂ] (Coord (A.baseDimension r))
  projected : ∀ v, π v = (k.E v).1
  base : (Coord (A.baseDimension r)) →ₗ[ℂ] BaseTangent j
  total : (Coord C.D.dim) →ₗ[ℂ] SemiharmonicTangent M₀
  covers : ∀ v, tangentProjection M₀ (total v) = base (π v)
  vertical : LinearMap.ker π ≃ₗ[ℂ] LinearMap.ker (tangentProjection M₀)
  restricted : ∀ v : LinearMap.ker π, total v.val = (vertical v).val

namespace JointReading
variable {k} (τ : JointReading k M₀)

theorem projection (v : (Coord C.D.dim)) :
    τ.π v = (fderiv ℝ k.Z a.val v).1 := by
  rw [τ.projected,k.velocity]

theorem vertical_injective {v w : LinearMap.ker τ.π}
    (h : sliceCoordinates M₀ (τ.total v.val) = sliceCoordinates M₀ (τ.total w.val)) : v = w := by
  apply τ.vertical.injective
  apply Subtype.ext
  rw [← τ.restricted,← τ.restricted]
  exact sliceCoordinates_injective M₀ h

variable [T2Space X₀] [CompactSpace X₀]

def ks : (Coord (A.baseDimension r)) →ₗ[ℂ] LinearMap.ker τ.π :=
  τ.vertical.symm.toLinearMap.comp ((liftClass M₀).comp ((residueMap P).comp τ.base))

def ksMap : (Coord (A.baseDimension r)) →L[ℂ] (Coord C.D.dim) :=
  ((LinearMap.ker τ.π).subtype.comp τ.ks).toContinuousLinearMap

theorem ks_vertical (μ : (Coord (A.baseDimension r))) : τ.π (τ.ksMap μ) = 0 := (τ.ks μ).property

theorem ks_reading (μ : (Coord (A.baseDimension r))) :
    sliceCoordinates M₀ (τ.total (τ.ksMap μ)) =
      fiberMap P (thetaAt P ((baseEquiv j).symm (τ.base μ))) := by
  change sliceCoordinates M₀ (τ.total (τ.ks μ).val) = _
  rw [τ.restricted,← residueMap_apply]
  change sliceCoordinates M₀ (τ.vertical (τ.vertical.symm _)).val = _
  rw [τ.vertical.apply_symm_apply]
  rfl

def IsResidual (T : (Coord (A.baseDimension r)) →L[ℂ] (Coord C.D.dim)) : Prop :=
  ∀ μ : (Coord (A.baseDimension r)), τ.π (T μ) = 0 ∧ ∀ m : BeltramiRep j,
    baseEquiv j (classOf m) = τ.base μ →
    ∃ p : cycles P.H, IsLimit (hitchinData M₀ m) p ∧
      sliceCoordinates M₀ (τ.total (T μ)) = fiberMap P ((gauges P.H).mkQ p)

theorem residue_iff (T) : τ.IsResidual T ↔ T = τ.ksMap := by
  constructor
  · intro hr
    apply ContinuousLinearMap.ext
    intro μ
    obtain ⟨ξ,hξ⟩ := (baseEquiv j).surjective (τ.base μ)
    obtain ⟨m,hm⟩ : ∃ m : BeltramiRep j, classOf m = ξ :=
      Quot.inductionOn ξ (fun m => ⟨m,rfl⟩)
    have h := (congrArg (baseEquiv j) hm).trans hξ
    obtain ⟨h₀,ht⟩ := hr μ
    obtain ⟨p,hp,he⟩ := ht m h
    refine congrArg Subtype.val (τ.vertical_injective (v := ⟨T μ,h₀⟩) (w := τ.ks μ) ?_)
    change sliceCoordinates M₀ (τ.total (T μ)) = sliceCoordinates M₀ (τ.total (τ.ksMap μ))
    rw [he,residue_class P (hitchinData M₀ m) hp
      ((baseEquiv j).eq_symm_apply.mpr h),τ.ks_reading]
  · rintro rfl μ
    refine ⟨τ.ks_vertical μ,fun m hm => ⟨thetaCycle P.H m,theta_limit (hitchinData M₀ m),?_⟩⟩
    rw [τ.ks_reading,← hm,Equiv.symm_apply_apply,thetaAt_class]

end JointReading
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
