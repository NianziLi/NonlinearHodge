import ComplexFiberBundle.Geometry.HodgeVariation.RelativeLeviLift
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


open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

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


universe u
variable {S : ComplexManifold.{u}} {Drel : HiggsMorphisms.Object S}
  {x : Drel.total.carrier}

namespace Coordinates
variable (d : Coordinates Drel x c) (l : NativeLift Drel x)

theorem against_vertical (hl : d.Stationary l) (hθ : d.KodairaSpencer)
    (μ : S.model) (u v : V P) :
    againstVertical P (d.base μ,u) v =
      levi P (d.harmonic (verticalHiggs Drel x μ)) u v := by
  have hh := (signed_stationary_rotation c (d.base μ) _ _
    (d.over_lift l μ) ((d.over_lift l (I • μ)).trans (map_smul d.base I μ))
    (hl μ) (hl (I • μ))).1.choose
  have e : d.harmonic (verticalHiggs Drel x μ) =
      theta P ((baseEquiv j).symm (d.base μ)) hh := by
    apply (d.test _ _).mpr
    rw [theta_spec _ hh,theta_eq]
    exact hθ μ
  unfold againstVertical mixedLevi
  dsimp only
  rw [mixed_harmonic _ hh,mixed_harmonic _ hh,e]
  rfl

theorem read_lift (k : ProductCoordinates c M W)
    (hk : ∀ b, signedDifferential c (k.lift b) = 0)
    (hl : d.Stationary l) (q : NativeLift Drel x) (μ : S.model) :
    k.joint.symm (d.total (q.val μ)) =
      (k.base.symm (d.base μ),k.coord (-d.harmonic (Splittings.difference q l μ))) := by
  have h : d.total (l.val μ) = k.lift (d.base μ) := by
    apply signed_pair_injective c
    exact Prod.ext ((d.over_lift l μ).trans (k.lift_proj _).symm)
      ((hl μ).trans (hk _).symm)
  rw [map_neg]
  apply k.joint.injective
  rw [k.joint.apply_symm_apply,k.joint_sub,← h]
  have e := d.harmonic_total (Splittings.difference q l μ)
  change d.total (l.val μ - q.val μ) =
    (Product.verticalMap c (d.harmonic (Splittings.difference q l μ))).val at e
  erw [map_sub] at e
  rw [← e,sub_sub_cancel]

theorem has_theta (k : ProductCoordinates c M W)
    (hk : ∀ b, signedDifferential c (k.lift b) = 0) :
    ∀ ξ, HasHarmonicTheta P ξ := by
  intro ξ
  have h := (signed_stationary_rotation c (baseEquiv j ξ) _ _
    (k.lift_proj _) (k.lift_proj _) (hk _) (hk _)).1.choose
  rwa [Equiv.symm_apply_apply] at h

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
