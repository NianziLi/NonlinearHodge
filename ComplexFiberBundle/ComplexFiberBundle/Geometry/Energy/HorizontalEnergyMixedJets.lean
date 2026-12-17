import ComplexFiberBundle.Geometry.Energy.HorizontalEnergyOnClasses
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
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] 
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Mixed
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent

/-- Evaluate the quarter-integral over the dual-number deformation,
with the original (1,0)-lift normalization. -/
def MixedDerivative (ξ : RealTangent j) (H : FixedPair Q)
    (d : Vertical H →ₗ[ℂ] ℂ) : Prop :=
  ∀ R : Deformation H, let v := integrateJet ξ (jetValue R)
    (2:ℂ) * v.fst = horizontal10 ξ (Quot.mk _ (reference H)) ∧
    (2:ℂ) * v.snd = d (jetClass R)

def mixedDifferential (ξ : RealTangent j) (H : FixedPair Q) : Vertical H →ₗ[ℂ] ℂ :=
  (2:ℂ) • omegaB H (thetaClass H ξ)

theorem mixedDifferential_eq (ξ : RealTangent j) (H : FixedPair Q) :
    mixedDifferential ξ H = (2:ℂ) • QuadraticIntegral.differential ξ H := by
  rw [mixedDifferential,(hamiltonianHiggsVectorField.{0,_,_,_,_,_} ξ H).1]

theorem mixedJet (ξ : RealTangent j) (H : FixedPair Q) :
    MixedDerivative ξ H (mixedDifferential ξ H) := by
  intro R
  dsimp only
  rw [differential_jet,horizontal10_eq,mixedDifferential_eq]
  exact ⟨rfl,rfl⟩

theorem mixed_unique (ξ : RealTangent j) (H : FixedPair Q) :
    ∃! d, MixedDerivative ξ H d := by
  refine ⟨_,mixedJet ξ H,?_⟩
  intro d hd
  apply LinearMap.ext
  intro v
  obtain ⟨R,rfl⟩ := deformation_exists v
  exact (hd R).2.symm.trans (mixedJet ξ H R).2

theorem mixed_value (ξ : RealTangent j) (H : FixedPair Q) (v : Vertical H) :
    mixedDifferential ξ H v = functional ξ (mixed H v) := by
  rw [mixedDifferential_eq,LinearMap.smul_apply,smul_eq_mul,differential_eq]
  ring

theorem mixed_along (ξ : RealTangent j) (H : FixedPair Q) (p : SmoothFamily H)
    (v : Vertical H) (hv : QuadraticInvariant.Velocity p v) :
    HasDerivAt (fun t => horizontal10 ξ (familyPoint p t)) (mixedDifferential ξ H v) 0 ∧
    HasDerivAt (fun t => realSlope ξ (familyPoint p t))
      (2 * (functional ξ (mixed H v)).re) 0 := by
  have h := (alongFamily ξ hv).2
  constructor
  · simp_rw [horizontal10_eq]
    rw [mixedDifferential_eq]
    exact h.const_mul 2
  · simp_rw [realSlope_eq]
    refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h).const_mul 4).congr_deriv ?_
    rw [Complex.reCLM_apply,differential_eq]
    norm_num [mul_re,Complex.div_re,Complex.div_im]
    ring

end Mixed

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
