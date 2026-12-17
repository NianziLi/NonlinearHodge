import ComplexFiberBundle.Geometry.Energy.JointProduct
import ComplexFiberBundle.Geometry.HodgeVariation.TwistedSimpsonPullback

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


omit [ConnectedSpace X] in
theorem conjugate_theta_eq (H : ∀ ξ, HasHarmonicTheta P ξ)
    (b : BaseTangent j) :
    conjugateTheta P ((baseEquiv j).symm b) (H _) =
      toClass P (I • A P (thetaOperator P H b)) := by
  let w := harmonicTheta P ((baseEquiv j).symm b) (H _)
  let v := thetaOperator P H b
  have h : dolClass P (ofPair v) = dolClass P w :=
    (toClass_eq P v).symm.trans ((thetaOperator_eq H b).trans
      (harmonicTheta_class P _ _).symm)
  have hw : project v = w.val := (verticalEquiv P).symm.injective h
  have hr : ofPair (A P v) = JA w :=
    Subtype.ext (class_of_rotation (reductionPairing P) _ v hw)
  rw [map_smul,toClass_eq,hr]
  rfl

namespace ProductCoordinates

variable (k : ProductCoordinates c M W) {U : Transport X G} (B₀ : Frames Z N U (ofHitchin c))
  (R : ReducedSurface Z N U K)

/-- The marked comparison equation on the original real horizontal
lift. The harmonic rotation acts on the unscaled Dolbeault coordinates. -/
theorem marked_dbar (hm : k.Marked B₀ R)
    (H : ∀ ξ, HasHarmonicTheta P ξ) (b : BaseTangent j) :
    (2 : ℝ)⁻¹ • (k.lift b + I • k.lift (I • b)) =
      (verticalMap c (I • A P (thetaOperator P H b))).val := by
  obtain ⟨ν,hν⟩ := hm (k.base.symm b)
  obtain ⟨η,hη⟩ := hm (k.base.symm (I • b))
  obtain ⟨h,hh⟩ := (rotation_on_classes B₀ b (k.lift b) (k.lift (I • b))
    (k.lift_proj b) (k.lift_proj _) ν η hν hη).1
  apply sliceCoordinates_injective c
  rw [verticalMap_class,← conjugate_theta_eq H b]
  exact hh

end ProductCoordinates

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
