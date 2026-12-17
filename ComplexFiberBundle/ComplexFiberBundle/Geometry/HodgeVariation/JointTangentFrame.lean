import ComplexFiberBundle.Geometry.HodgeVariation.MarkedRotation
import ComplexFiberBundle.Geometry.Energy.CoarseHorizontal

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
set_option maxHeartbeats 2700000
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

variable {p : X} {κ : Type*} {N : ParallelCover X p κ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℝ Z]
  [ChartedSpace Z G] [LieGroup 𝓘(ℂ, Z) ∞ G]
  {K : CompactForm Z G} [ConnectedSpace X]
variable {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {E : M × W → ℝ} {s₀ : M} {μ : BaseTangent j → M}
  {i : M →L[ℝ] M} {a : W → W →L[ℝ] W}
  {c : HitchinConnection P D}

namespace Product


open NonlinearHodge.PaperGeometry

variable {S : ComplexManifold} {J : HiggsMorphisms.Object S}
  {x : J.total.carrier}


/-- Complex tangent coordinates on the smooth joint moduli and its
projection. The operator of the marked connection is not part of the
coordinate data. -/
structure JointTangent (J : HiggsMorphisms.Object S) (x : J.total.carrier)
    (c : HitchinConnection P D) where
  base : S.model ≃ₗ[ℂ] BaseTangent j
  total : J.total.model ≃ₗ[ℂ] SemiharmonicTangent c
  project_total : ∀ v : J.total.model, tangentProjection c (total v) =
    base (TangentSequence.projection (E := J.total.model) (B := S.model) J.projection x v)

namespace JointTangent

variable (d : JointTangent J x c)

def vertical : NativeVertical J x ≃ₗ[ℂ] LinearMap.ker (tangentProjection c) where
  toFun v := ⟨d.total v.val,by erw [LinearMap.mem_ker,d.project_total,v.property,map_zero]⟩
  invFun v := ⟨d.total.symm v.val,by
    erw [LinearMap.mem_ker]
    apply d.base.injective
    erw [← d.project_total,d.total.apply_symm_apply,v.property,map_zero]⟩
  left_inv v := Subtype.ext (d.total.symm_apply_apply _)
  right_inv v := Subtype.ext (d.total.apply_symm_apply _)
  map_add' v w := Subtype.ext (map_add d.total _ _)
  map_smul' a v := Subtype.ext (map_smul d.total _ _)

def lift (q : BaseTangent j →ₗ[ℝ] SemiharmonicTangent c)
    (hq : ∀ b, tangentProjection c (q b) = b) : NativeLift J x := by
  let L := (d.total.symm.restrictScalars ℝ).toLinearMap.comp
    (q.comp (d.base.restrictScalars ℝ).toLinearMap)
  refine ⟨L,?_⟩
  intro μ
  apply d.base.injective
  change d.base (TangentSequence.projection (E := J.total.model) (B := S.model) J.projection x
      (d.total.symm (q (d.base μ)))) = d.base μ
  erw [← d.project_total,d.total.apply_symm_apply,hq]

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem lift_total (q : BaseTangent j →ₗ[ℝ] SemiharmonicTangent c)
    (hq : ∀ b, tangentProjection c (q b) = b) (μ : S.model) :
    d.total ((d.lift q hq).val μ) = q (d.base μ) := d.total.apply_symm_apply _

/-- The complex Dolbeault tangent formula in terms of the deformation
class of the contraction of Φ with the Beltrami representative. -/
def IsTheta : Prop :=
  ∀ μ : S.model, sliceCoordinates c (d.total (J.theta x μ)) =
    fiberMap P (thetaAt P ((baseEquiv j).symm (d.base μ)))

variable (k : ProductCoordinates c M W) (hp : k.Potential E i a)

def toHarmonic : NativeVertical J x ≃ₗ[ℂ] V P :=
  d.vertical.trans (k.inclusion hp).symm

theorem total_vertical (v : NativeVertical J x) :
    d.total v.val = (verticalMap c (d.toHarmonic k hp v)).val :=
  congrArg Subtype.val ((k.inclusion hp).apply_symm_apply (d.vertical v)).symm

theorem total_test (v : NativeVertical J x) (u : V P) :
    d.toHarmonic k hp v = u ↔ d.total v.val = (verticalMap c u).val := by
  rw [d.total_vertical k hp v]
  exact ⟨fun h => congrArg (fun w => (verticalMap c w).val) h,
    fun h => k.vertical_injective hp (Subtype.ext h)⟩

theorem theta (hθ : d.IsTheta) (H : ∀ ξ, HasHarmonicTheta P ξ) (μ : S.model) :
    d.toHarmonic k hp (verticalHiggs J x μ) = thetaOperator P H (d.base μ) := by
  apply (d.total_test k hp _ _).mpr
  apply sliceCoordinates_injective c
  rw [verticalMap_class,thetaOperator_eq]
  exact hθ μ

end JointTangent

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
