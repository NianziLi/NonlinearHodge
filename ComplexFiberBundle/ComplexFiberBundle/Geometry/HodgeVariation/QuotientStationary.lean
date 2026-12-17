import ComplexFiberBundle.Geometry.HodgeVariation.QuotientResidualMap
import ComplexFiberBundle.Geometry.HodgeVariation.CharacterCorrections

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



namespace JointReading
variable {k} (τ : JointReading k M₀)

theorem lift_projection (μ : (Coord (A.baseDimension r))) : τ.π (k.horizontalMap μ) = μ := by
  rw [τ.projected,k.horizontalMap_spec]

theorem lift_base (μ : (Coord (A.baseDimension r))) :
    tangentProjection M₀ (τ.total (k.horizontalMap μ)) = τ.base μ := by
  rw [τ.covers,τ.lift_projection]

/-- The actual marked comparison has vanishing character derivative
on the tangent of the horizontal section. -/
def Corrections : Prop :=
  ∀ v : (Coord C.D.dim), (k.E v).2 = 0 → ∃ (w : semiharmonicTriples P) (ζ : Sec J),
      tangentClass M₀ w = τ.total v ∧ Correction (oppositeTriple w) ζ

def antiholomorphic (μ : (Coord (A.baseDimension r))) : LinearMap.ker τ.π :=
  ⟨(2:ℝ)⁻¹ • (k.horizontalMap μ + I • k.horizontalMap (I • μ)), by
    change τ.π _ = 0
    change (τ.π.restrictScalars ℝ) ((2:ℝ)⁻¹ • _) = 0
    rw [map_smul,LinearMap.restrictScalars_apply,map_add,map_smul,τ.lift_projection,
      τ.lift_projection,smul_smul,I_mul_I,neg_one_smul,add_neg_cancel,smul_zero]⟩

variable [T2Space X₀] [CompactSpace X₀]

theorem stationary (h : τ.Corrections) (μ : (Coord (A.baseDimension r))) :
    signedDifferential M₀ (τ.total (k.horizontalMap μ)) = 0 :=
  stationary_of_character_corrections M₀ τ.total (fun v => (k.E v).2) h _
    (by rw [k.horizontalMap_spec])

def harmonic : LinearMap.ker τ.π ≃ₗ[ℂ] V P :=
  τ.vertical.trans (intoKernel M₀).symm

theorem test (v : LinearMap.ker τ.π) (u : V P) :
    τ.harmonic v = u ↔ sliceCoordinates M₀ (τ.total v.val) = fiberMap P (toClass P u) := by
  rw [τ.restricted,← intoKernel_class M₀ u]
  change (intoKernel M₀).symm (τ.vertical v) = u ↔ _
  rw [LinearEquiv.symm_apply_eq]
  exact ⟨fun h => by rw [h],fun h => Subtype.ext (sliceCoordinates_injective M₀ h)⟩

theorem dbar (hc : τ.Corrections) (μ : (Coord (A.baseDimension r))) :
    τ.harmonic (τ.antiholomorphic μ) =
      I • ComplexFiberBundle.Geometry.Energy.VerticalHarmonic.A P (τ.harmonic (τ.ks μ)) := by
  obtain ⟨h,hh⟩ := (signed_stationary_rotation M₀ (τ.base μ) _ _
    (τ.lift_base μ) ((τ.lift_base (I • μ)).trans (map_smul τ.base I μ))
    (τ.stationary hc μ) (τ.stationary hc (I • μ))).1
  let ξ := (baseEquiv j).symm (τ.base μ)
  let u := harmonicTheta P ξ h
  obtain ⟨v,hv⟩ := h
  have he : τ.harmonic (τ.ks μ) = v := by
    apply (τ.test _ _).mpr
    erw [toClass_eq P v]
    have eh : dolClass P (ofPair v) = thetaAt P ξ :=
      (congrArg (verticalEquiv P).symm hv).trans ((verticalEquiv P).symm_apply_apply _)
    erw [eh]
    exact τ.ks_reading μ
  have hr : ofPair (ComplexFiberBundle.Geometry.Energy.VerticalHarmonic.A P v) = JA u :=
    Subtype.ext (class_of_rotation (reductionPairing P) _ v hv)
  have eq : τ.total (τ.antiholomorphic μ).val =
      (2:ℝ)⁻¹ • (τ.total (k.horizontalMap μ) + I • τ.total (k.horizontalMap (I • μ))) := by
    change (τ.total.restrictScalars ℝ) ((2:ℝ)⁻¹ • (k.horizontalMap μ +
      I • k.horizontalMap (I • μ))) = _
    rw [map_smul,LinearMap.restrictScalars_apply,map_add,map_smul]
  erw [he,τ.test,eq,map_smul (toClass P) I,toClass_eq P (ComplexFiberBundle.Geometry.Energy.VerticalHarmonic.A P v),hr]
  exact hh

end JointReading
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
