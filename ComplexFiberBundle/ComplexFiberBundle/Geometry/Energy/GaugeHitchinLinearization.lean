import ComplexFiberBundle.Geometry.Energy.HitchinGaugeRestriction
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

/-- Linearization of both equations at (0,0,Φ). The (0,1)
connection coefficient has speed c. The area determinant has no
linear term, since the coframe coefficient vanishes at the center. -/
def Linearized (P : HiggsData Q.adjoint) (m : BeltramiRep j)
    (c : Bar Q.adjoint) (a : Hol Q.adjoint) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∃ d e u : L,
    ChernAt P i (c.val i) z d ∧
    DbarAt (fun w => -(P.dag i w (c.val i w))) z e ∧
    ChernAt P i (fun w => (higgsFactor*m.v i w) • P.H.a i w) z u ∧
    DbarAt (a.val i) z (u - ⁅c.val i z,P.H.a i z⁆) ∧
    d - e + ⁅higgsFactor • a.val i z,adjointPart P i z⁆ +
      ⁅higgsPart P i z,P.dag i z (higgsFactor • a.val i z)⁆ = 0

theorem linearized (w : semiharmonicTriples P) :
    Linearized P (curvePart w) (higgsFactor • w.val.2.1) w.val.2.2 := by
  intro i z hz
  obtain ⟨d,e,hc,hb,h⟩ := (fixedReduction w).curvature i z hz
  obtain ⟨u,hu,ha⟩ := (recoverSemiharmonic w).closed i z hz
  refine ⟨d,e,u,hc,?_,?_,?_,?_⟩
  · simp only [Submodule.coe_smul,Pi.smul_apply,map_smulₛₗ,starFactor,neg_smul,neg_neg]
    simpa only [fixedReduction,Submodule.coe_zero,Pi.zero_apply,add_zero] using hb
  · rw [show (fun t => (higgsFactor*(curvePart w).v i t) • P.H.a i t) =
        beltramiHiggs P (curvePart w) i from by
      funext t
      rw [beltramiHiggs,higgsPart,smul_smul,mul_comm]]
    exact hu
  · simp only [Submodule.coe_smul,Pi.smul_apply,smul_lie]
    rw [← lie_skew (w.val.2.1.val i z),smul_neg,sub_neg_eq_add,add_comm]
    simpa only [higgsPart,smul_lie] using ha
  · simpa only [fixedReduction,Submodule.coe_zero,Pi.zero_apply,lie_zero,add_zero] using h

end GaugeEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
