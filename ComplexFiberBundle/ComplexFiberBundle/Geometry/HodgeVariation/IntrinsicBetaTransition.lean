import ComplexFiberBundle.Geometry.HodgeVariation.IntrinsicBetaReading
import ComplexFiberBundle.Geometry.HodgeVariation.ProductVelocityChange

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

variable {C' : GeometricChart plots} {a' : C'.D.Pts}
    {B' : QuotientChart L (curveCoordinates A)} {b' : B'.D.Pts}
    (k' : ProductGerm H (flatProduct N L).product C' a' B' b' r)

theorem betaBack_change (hr : ParamStable plots) (hc : C.c a = C'.c a')
    (v : Coord C.D.dim) :
    k'.betaBack (fderiv ℂ (C.transition C') a.val v) =
      fderiv ℂ (B.transition B') b.val (k.betaBack v) := by
  simp only [betaBack,linearPart]
  rw [← map_smul (fderiv ℂ (C.transition C') a.val) I v,
    k.velocity_change k' hr hc,k.velocity_change k' hr hc,
    ← Complex.coe_smul,← Complex.coe_smul (Real.sqrt 2)⁻¹,map_smul (fderiv ℂ (B.transition B') b.val),map_sub,map_smul (fderiv ℂ (B.transition B') b.val)]

theorem vertical_lift_change (hr : ParamStable plots) (hc : C.c a = C'.c a')
    (w : ↥(verticalTangent B s b)) :
    k'.E.symm (0,k.fiberTransition k' hc w) =
      fderiv ℂ (C.transition C') a.val (k.E.symm (0,w)) := by
  apply k'.E.injective
  rw [k'.E.apply_symm_apply]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [k.base_velocity_change k' hr hc,k.E.apply_symm_apply]
  · rw [k.velocity_change k' hr hc,k.E.apply_symm_apply]
    rfl

theorem betaForth_change (hr : ParamStable plots) (hc : C.c a = C'.c a')
    (w : ↥(verticalTangent B s b)) :
    k'.betaForth (k.fiberTransition k' hc w) =
      fderiv ℂ (C.transition C') a.val (k.betaForth w) := by
  simp only [betaForth,linearPart]
  rw [← map_smul (k.fiberTransition k' hc) I w,
    k.vertical_lift_change k' hr hc,k.vertical_lift_change k' hr hc,
    ← Complex.coe_smul,← Complex.coe_smul (Real.sqrt 2)⁻¹,map_smul,map_sub,map_smul]

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
