import ComplexFiberBundle.Geometry.HodgeVariation.InfiniteHarmonicNorm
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


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The integral of the moving norm density is smooth in the original
chart parameter, even before changing to product coordinates. -/
theorem smooth_moving_density (F : Family M j) (N : Partition j)
    (π : V → M) (dπ : ContDiffAt ℝ ∞ π 0)
    {a b : V → ι → ℂ → L}
    (ha : SmoothField j 0 a) (hb : SmoothField j 0 b) :
    ContDiffAt ℝ ∞ (fun y => N.integral (fun i z =>
      2 * det ((beltrami F (π y - π 0)).v i z) * (kill (a y i z) (b y i z)).re)) 0 := by
  apply weighted_smooth N
  intro i z hz
  let m := fun p : V × ℂ => π p.1 - π 0
  have hc : ContDiffAt ℝ ∞ (fun p : V × ℂ => (F.m (m p)).v i p.2) (0,z) := by
    have hs : ContDiffAt ℝ ∞ (fun p : M × ℂ => (F.m p.1).v i p.2) (m (0,z),z) := by
      simpa only [m,sub_self] using F.smooth i z hz
    exact hs.comp (f := fun p : V × ℂ => (m p,p.2)) (0,z)
      (((dπ.comp ((0:V),z) contDiffAt_fst).sub contDiffAt_const).prodMk contDiffAt_snd)
  have hg : ContDiffAt ℝ ∞ (fun p : V × ℂ => (beltrami F (m p)).v i p.2) (0,z) :=
    contDiffAt_const.mul hc
  have hd : ContDiffAt ℝ ∞ (fun p : V × ℂ => det ((beltrami F (m p)).v i p.2)) (0,z) := by
    simp only [det, Complex.normSq_apply]
    have hr := Complex.reCLM.contDiff.contDiffAt.comp _ hg
    have hi := Complex.imCLM.contDiff.contDiffAt.comp _ hg
    exact contDiffAt_const.sub ((hr.mul hr).add (hi.mul hi))
  exact (contDiffAt_const.mul hd).mul (smooth_killing ha hb i z hz)

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
