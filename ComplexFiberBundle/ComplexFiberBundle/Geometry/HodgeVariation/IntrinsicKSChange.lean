import ComplexFiberBundle.Geometry.HodgeVariation.SmoothResidualField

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
    {s t r : S}
    {N : MarkedNeighborhood A s} {M : MarkedNeighborhood A t}
    {D D' : Type*} {plots : Plots D} {plots' : Plots D'} {U U' : Set S}
    {H : D ≃ Part L A U} {H' : D' ≃ Part L A U'}
    {C : GeometricChart plots} {C' : GeometricChart plots'} {a : C.D.Pts} {a' : C'.D.Pts}
    {B B' : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {b' : B'.D.Pts}

namespace ProductGerm

variable (k : ProductGerm H (flatProduct N L).product C a B b r)
    (k' : ProductGerm H' (flatProduct M L).product C' a' B' b' r)

theorem ks_velocity_change (F : Coord C.D.dim →L[ℂ] Coord C'.D.dim)
    (J : ↥(verticalTangent B s b) ≃ₗ[ℂ] ↥(verticalTangent B' t b'))
    (h₂ : ∀ v, (k'.E (F v)).2.val = (J (k.E v).2).val)
    (h₁ : ∀ v, (k'.E (F v)).1 = (k.E v).1) :
    (∀ μ, F (k.ksField μ) = k'.ksField μ) ∧ ∀ v, F (k.ksTensor v) = k'.ksTensor (F v) := by
  have hs (μ : Coord (A.baseDimension r)) :
      F (k.E.symm (μ,0)) = k'.E.symm (μ,0) := by
    apply k'.E.injective
    rw [k'.E.apply_symm_apply]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [h₁,k.E.apply_symm_apply]
    · rw [h₂,k.E.apply_symm_apply]
      exact congrArg Subtype.val (map_zero J)
  have hbar (μ : Coord (A.baseDimension r)) : F (k.gmBar μ) = k'.gmBar μ := by
    unfold gmBar
    rw [← Complex.coe_smul,← Complex.coe_smul (2:ℝ)⁻¹,map_smul,map_add,map_smul,hs,hs]
  have ht (v : Coord C.D.dim) : F (k.characterTurn v) = k'.characterTurn (F v) := by
    apply k'.E.injective
    unfold characterTurn
    rw [k'.E.apply_symm_apply]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [h₁,k.E.apply_symm_apply]
    · rw [h₂,k.E.apply_symm_apply]
      change (J (I • (k.E v).2)).val = I • (k'.E (F v)).2.val
      exact (congrArg Subtype.val (map_smul J I (k.E v).2)).trans
        (congrArg (fun x => I • x) (h₂ v).symm)
  have hp (v : Coord C.D.dim) :
      F (k.horizontalProjection v) = k'.horizontalProjection (F v) := by
    rw [horizontalProjection_eq,horizontalProjection_eq,hs,h₁]
  constructor
  · intro μ
    rw [ksField,ksField,map_neg,map_smul,ht,hbar]
  · intro v
    rw [ksTensor,ksTensor,map_neg,map_smul,ht,← Complex.coe_smul,← Complex.coe_smul (2:ℝ)⁻¹,
      map_smul,map_add,map_smul,hp,hp,map_smul]

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
