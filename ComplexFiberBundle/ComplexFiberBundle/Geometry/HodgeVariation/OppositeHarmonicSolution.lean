import ComplexFiberBundle.Geometry.HodgeVariation.ReadReflectedSolution
import ComplexFiberBundle.Geometry.HodgeVariation.ReflectedChoice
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
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open ProductVariation

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {n : ℕ} {g₀ : GroupFrame G L n}
    {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Qw : W → Principal g₀ j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}

variable {F : Family M j} {c : ∀ w, HitchinConnection (Pw w) (Dw w)}

open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

variable {a b : M × W → ι → ℂ → L} {v : M × W}

/- To return from the negative Higgs normalization to the original
one, reflect the moving compact reduction about the central reduction.
The real parameter, complex structure and marked curve are unchanged. -/
omit [T2Space X] [CompactSpace X] [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem ReadsSolution.opposite
    (hr : ReadsSolution F (fun w => oppositeConnection (c w)) a b v) :
    ReadsSolution F c (-a) (-b) v := by
  apply hr.of_reflected
  intro K
  exact reflected_choice (Pw v.2) K

omit [T2Space X] [CompactSpace X] [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem ReadsSolution.restore
    (hr : ReadsSolution F (fun w => oppositeConnection (c w)) (-a) (-b) v) :
    ReadsSolution F c a b v := by
  simpa only [neg_neg] using hr.opposite

omit [T2Space X] [CompactSpace X] [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem ReadsSolution.restore_field
    {d : ι → ℂ → L} {τ : ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (hr : ReadsSolution F (fun w => oppositeConnection (c w)) (fun _ => -d)
      (fun _ i z => τ i z (-d i z)) v) :
    ReadsSolution F c (fun _ => d) (fun _ i z => τ i z (d i z)) v := by
  apply ReadsSolution.restore
  change ReadsSolution F (fun w => oppositeConnection (c w)) (fun _ => -d)
    (fun _ i z => -(τ i z (d i z))) v
  simpa only [map_neg] using hr

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
