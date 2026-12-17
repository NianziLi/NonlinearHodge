import ComplexFiberBundle.Geometry.Energy.FiniteGaugeHiggsNorm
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

/-- Hitchin equations in the fixed holomorphic frames, with compact
connection displacement (c,−c*) and moving Higgs field (a,ba).
The central curvature is -[q,q*]. The moving bracket has area factor
1−|b|². The differential operators use the central Chern connection. -/
def Equations (P : HiggsData Q.adjoint) (S : Config Q) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∃ d e u : L,
    ChernAt P i (S.c.val i) z d ∧
    DbarAt (fun w => -(P.dag i w (S.c.val i w))) z e ∧
    ChernAt P i (fun w => S.b.v i w • S.a.val i w) z u ∧
    DbarAt (S.a.val i) z (u - ⁅S.c.val i z,S.a.val i z⁆ -
      ⁅P.dag i z (S.c.val i z),S.b.v i z • S.a.val i z⁆) ∧
    d - e - ⁅P.dag i z (S.c.val i z),S.c.val i z⁆ - ⁅higgsPart P i z,adjointPart P i z⁆ +
      (det (S.b.v i z) : ℂ) •
        ⁅higgsFactor • S.a.val i z,P.dag i z (higgsFactor • S.a.val i z)⁆ = 0

def centralConfig (P : HiggsData Q.adjoint) : Config Q :=
  ⟨zeroBase j,by intro i z _; change ‖(0:ℂ)‖ < 1; simp,0,BeltramiEnergy.center P⟩

theorem central_equations (C : HitchinConnection P D) : Equations P (centralConfig P) := by
  intro i z hz
  have he : ChernAt P i (fun _ => (0:L)) z 0 := by
    simp only [ChernAt,map_zero]
    exact DbarAt.zero z
  refine ⟨0,0,0,he,?_,?_,?_,?_⟩
  · simp only [centralConfig,Submodule.coe_zero,Pi.zero_apply,map_zero,neg_zero]
    exact DbarAt.zero z
  · simp only [centralConfig,zeroBase,zero_smul]
    exact he
  · simp only [centralConfig,Submodule.coe_zero,Pi.zero_apply,map_zero,zero_lie,sub_zero]
    have h := DbarAt.scale (C.holomorphic i z hz) higgsFactor⁻¹
    have hn : higgsFactor ≠ 0 := by simp [higgsFactor]
    simpa only [higgsPart,inv_smul_smul₀ hn,smul_zero] using! h
  · simp [centralConfig,zeroBase,det,BeltramiEnergy.center,higgsPart,adjointPart]

/-- Restriction of the finite compact gauge quotient to Hitchin
solutions. In particular this includes its smooth stable locus. -/
abbrev Solution (P : HiggsData Q.adjoint) :=
  {x : GaugeClass P // ∃ S : Config Q, Equations P S ∧ point P S = x}

def centralSolution (C : HitchinConnection P D) : Solution P :=
  ⟨point P (centralConfig P),centralConfig P,central_equations C,rfl⟩

variable [T2Space X] [CompactSpace X]

def energy (P : HiggsData Q.adjoint) (x : Solution P) : ℝ := squaredNorm P x.val

theorem energy_formula (M : Partition j) (x : Solution P) (S : Config Q) (hx : point P S = x.val) :
    energy P x =
      M.integral (fun i z => wedgeDensity (realField P S.a S.b i z)
        (fun v => realField P S.a S.b i z (structureAt (S.b.v i z) v))) := by
  rw [energy,← hx,norm_wedge P M]

end GaugeEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
