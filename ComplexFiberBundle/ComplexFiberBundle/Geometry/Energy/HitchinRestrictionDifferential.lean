import ComplexFiberBundle.Geometry.Energy.SemiharmonicGaugeJets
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

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace GaugeEnergy
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}

variable [CompactSpace X] [T2Space X] (C : HitchinConnection P D)

/-- Differential of the restriction of the squared norm to the
Hitchin tangent. Test the finite gauge invariant function on smooth
representatives of all its first-order solution jets. -/
def RestrictionDerivative (d : SemiharmonicTangent C →ₗ[ℝ] ℝ) : Prop :=
  ∀ (W : FamilyOfPairs P ℝ) (w : semiharmonicTriples P),
    Tangent W 1 w →
    Linearized P (curvePart w) (higgsFactor • w.val.2.1) w.val.2.2 →
    HasDerivAt (fun t => squaredNorm P (projection W t)) (d (tangentClass C w)) 0

theorem norm_restricts :
    RestrictionDerivative C (normDifferential C) := by
  intro W w h _
  obtain ⟨M⟩ := partition_exists j
  have hd := (tests_unique C).exists.choose_spec M W.F W.fields w h.1
  exact hd.congr_of_eventuallyEq (gauge_germ W M)

theorem restriction_unique :
    ∃! d : SemiharmonicTangent C →ₗ[ℝ] ℝ, RestrictionDerivative C d := by
  refine ⟨normDifferential C,norm_restricts C,?_⟩
  intro d hd
  apply LinearMap.ext
  intro x
  obtain ⟨W,w,rfl,_,h,hL,_⟩ := all_jets C x
  exact (hd W w h hL).unique (norm_restricts C W w h hL)

/-- The derivative of E = squaredNorm restricted to the differential
of the inclusion of the Hitchin equations on the tangent quotient. -/
def energyD : SemiharmonicTangent C →ₗ[ℝ] ℝ :=
  (restriction_unique C).exists.choose

theorem energyD_eq : energyD C = normDifferential C :=
  (restriction_unique C).unique (restriction_unique C).exists.choose_spec (norm_restricts C)

theorem energyD_spec : RestrictionDerivative C (energyD C) :=
  (restriction_unique C).exists.choose_spec

theorem solution_derivative (q : ℝ → Solution P) (W : FamilyOfPairs P ℝ)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), (q t).val = projection W t)
    (w : semiharmonicTriples P) (hw : Tangent W 1 w) :
    q 0 = centralSolution C ∧
    HasDerivAt (fun t => energy P (q t)) (energyD C (tangentClass C w)) 0 := by
  refine ⟨Subtype.ext (h.self_of_nhds.trans (projection_zero W)),?_⟩
  apply (energyD_spec C W w hw (linearized w)).congr_of_eventuallyEq
  filter_upwards [h] with t ht
  rw [energy,ht]

end GaugeEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
