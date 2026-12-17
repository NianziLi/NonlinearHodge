import ComplexFiberBundle.Geometry.Energy.ComplexEnergySplitting
import ComplexFiberBundle.Geometry.HodgeVariation.JointModuliDolbeaultDifference

/-! At the marked point, harmonic vertical pairs map to the tangent of the
joint space by adjoining the zero Beltrami differential. The image is
the full kernel. Injectivity will follow from the vertical potential. -/
noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Connection
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
variable {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open NzLean.VariationNonabelianHodgeStructure.LiftComparison
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open GaugeEnergy

open ComplexFiberBundle.Geometry.HodgeVariation
namespace Product

variable (c : HitchinConnection P D)

/-- Recover the harmonic gauge equation from the closedness of the C-rotation. -/
theorem harmonic_pair (v : V P) :
    JointDolbeault.HarmonicPair P ⟨v.val.1,(toCycle P v).property.1⟩
      ⟨v.val.2,(toCycle P v).property.2.1⟩ := by
  refine ⟨(toCycle P v).property,?_⟩
  intro i z hz
  have hd := (toCycle P (C P v)).property.2.2 i z hz
  change DbarAt ((C P v).val.2 i) z
    (higgsFactor • ⁅P.H.a i z, (C P v).val.1 i z⁆) at hd
  have he : (C P v).val.2 i = fun w => -P.dag i w (v.val.1 i w) :=
    funext (fun w => (C_apply P v i w).2)
  rw [he,(C_apply P v i z).1, ← smul_lie] at hd
  change ChernAt P i (v.val.1 i) z ⁅compactAdjoint P i z (higgsPart P i z),v.val.2 i z⁆
  unfold ChernAt
  rw [← dag_in_reduction,dag_bracket P i z hz,dag_square]
  rw [← lie_skew]
  simpa only [higgsPart,neg_one_smul,neg_neg] using hd.scale (-1 : ℂ)

theorem harmonic_belongs (v : V P) :
    fiberMap P (toClass P v) ∈ semiharmonicClasses c := by
  have hs := (semiharmonic_at_zero P _ _).mpr (harmonic_pair v)
  exact ⟨representative hs,rfl⟩

/-- The canonical complex linear map induced by (β,ψ) ↦ (0,β,ψ). -/
def verticalMap : V P →ₗ[ℂ] LinearMap.ker (tangentProjection c) where
  toFun v := ⟨⟨fiberMap P (toClass P v),harmonic_belongs c v⟩,by
    change df P (fiberMap P (toClass P v)) = 0
    exact fiberMap_vertical P (toClass P v)⟩
  map_add' v w := by
    apply Subtype.ext
    apply Subtype.ext
    change fiberMap P (toClass P (v+w)) = fiberMap P (toClass P v) + fiberMap P (toClass P w)
    rw [map_add,map_add]
  map_smul' r v := by
    apply Subtype.ext
    apply Subtype.ext
    change fiberMap P (toClass P (r • v)) = r • fiberMap P (toClass P v)
    rw [map_smul,map_smul]

theorem verticalMap_class (v : V P) :
    sliceCoordinates c (verticalMap c v).val = fiberMap P (toClass P v) := rfl

theorem verticalMap_onto : Function.Surjective (verticalMap c) := by
  intro u
  obtain ⟨a,ha⟩ := vertical_represented c u.val u.property
  refine ⟨a,Subtype.ext ((sliceCoordinates_injective c) ?_)⟩
  rw [verticalMap_class c a, toClass_eq P a]
  exact ha.symm

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
