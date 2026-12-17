import ComplexFiberBundle.Geometry.Energy.EnergyFirstVariation
import ComplexFiberBundle.Geometry.HodgeVariation.GeometricHiggsVariation
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalHiggsComparison
import Mathlib.Analysis.SpecialFunctions.Exponential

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
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Mixed
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}

/-- The Beltrami pairing is complex linear in the *base* argument
as well. Work on the quotient without selecting chart markings. -/
theorem functional_scale (c : ℂ) (m : BeltramiRep j) (q : quadratic j) :
    functional (classOf (scaleBeltrami c m)) q = c * functional (classOf m) q := by
  obtain ⟨M⟩ := partition_exists j
  have hf (b : BeltramiRep j) (r : quadratic j) :
      functional (classOf b) r = chartIntegral M.atlas b r :=
    ((coordinateIndependenceAndDescent.{_,_,_,0,0} (classOf b) b rfl).1 b rfl _ M.atlas r).symm
  rw [hf,← smul_eq_mul,← map_smul,hf]
  unfold chartIntegral
  congr 1
  apply tsum_congr
  intro a
  unfold localIntegral
  apply integral_congr_ae
  filter_upwards with z
  simp only [scaleBeltrami,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
  ring

def rotateBase (ξ : RealTangent j) := (baseEquiv j).symm (I • baseEquiv j ξ)

theorem functional_rotate (ξ : RealTangent j) (q : quadratic j) :
    functional (rotateBase ξ) q = I * functional ξ q := by
  refine Quot.inductionOn ξ ?_
  intro m
  change functional (rotateBase (classOf m)) q = I * functional (classOf m) q
  have e : rotateBase (classOf m) = classOf (scaleBeltrami I m) := by
    apply (baseEquiv j).injective
    rw [rotateBase,Equiv.apply_symm_apply]
    exact ((baseChanges j).mkQ.map_smul I (baseForm m)).symm
  rw [e,functional_scale]

omit [FiniteDimensional ℂ L] in
theorem phi_rotate (ξ : RealTangent j) (s : SolutionClass Q) :
    phiMu Q (rotateBase ξ) s = I * phiMu Q ξ s := by
  change (1/4:ℂ) * functional (rotateBase ξ) (onGauge Q s) =
    I * ((1/4:ℂ) * functional ξ (onGauge Q s))
  rw [functional_rotate]
  ring

end Mixed

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
