import ComplexFiberBundle.Geometry.HodgeVariation.JointHitchinMetric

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

namespace JointTangent
variable (d : JointTangent J x c) (k : ProductCoordinates c M W)
  (hp : k.Potential E i a) (H : ∀ ξ, HasHarmonicTheta P ξ)

theorem gm_total (μ : S.model) :
    d.total ((d.native k hp H).gm.val μ) = k.lift (d.base μ) :=
  d.lift_total _ k.lift_proj μ

theorem symplectic_total (μ : S.model) :
    d.total ((d.native k hp H).symplectic.val μ) = k.corrected H (d.base μ) :=
  d.lift_total _ (k.corrected_proj H) μ

theorem dbar_total (μ : S.model) :
    let r := d.native k hp H
    d.total (Splittings.difference (nativeHolPart J x r.gm) r.gm μ).val =
      (2 : ℝ)⁻¹ • (k.lift (d.base μ) + I • k.lift (I • d.base μ)) := by
  let r := d.native k hp H
  change d.total (r.gm.val μ - (nativeHolPart J x r.gm).val μ) = _
  apply smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have h (v : J.total.model) : d.total ((2:ℝ) • v) = (2:ℝ) • d.total v :=
    (d.total.restrictScalars ℝ).map_smul _ _
  have hg (v : S.model) : d.total (r.gm.val v) = k.lift (d.base v) := d.gm_total k hp H v
  erw [← h,smul_sub,two_nativeHolPart_apply,map_sub,map_sub,h,map_smul d.total I,hg,hg,map_smul d.base I,two_smul]
  abel

theorem joint_equations {U : Transport X G} (B₀ : Frames Z N U (ofHitchin c))
    (R : ReducedSurface Z N U K) (hm : k.Marked B₀ R) (hθ : d.IsTheta) :
    (d.native k hp H).JointEquations := by
  constructor
  · intro μ
    apply Subtype.ext
    apply d.total.injective
    erw [d.dbar_total,k.marked_dbar B₀ R hm H (d.base μ)]
    exact ((d.total_test k hp _ _).mp (by
      rw [map_smul,d.native_A,d.theta k hp hθ H])).symm
  · intro μ
    let r := d.native k hp H
    apply Subtype.ext
    apply d.total.injective
    change d.total (r.gm.val μ - r.symplectic.val μ) = _
    erw [map_sub,d.gm_total k hp H,d.symplectic_total k hp H,k.corrected_apply,sub_sub_cancel]
    exact ((d.total_test k hp _ _).mp (by
      rw [d.hReal,map_sub,d.native_A,d.native_B,d.theta k hp hθ H,shift_apply,AB])).symm

/-- The two real joint equations recover every reciprocal twisted Simpson
equation and the isometric complex-linear rotation of the vertical tangent. -/
theorem laws {U : Transport X G} (B₀ : Frames Z N U (ofHitchin c))
    (R : ReducedSurface Z N U K) (hm : k.Marked B₀ R) (hθ : d.IsTheta) :
    (d.native k hp H).Laws :=
  ((d.native k hp H).laws_iff_joint (d.quaternionic k hp H)
    (d.dolbeault k hp H)).mpr (d.joint_equations k hp H B₀ R hm hθ)

end JointTangent

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
