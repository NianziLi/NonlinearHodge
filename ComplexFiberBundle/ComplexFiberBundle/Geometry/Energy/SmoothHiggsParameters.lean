import ComplexFiberBundle.Geometry.Energy.HorizontalConformalDerivative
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

namespace Horizontal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A family of real Higgs fields in the coframes of F, with fixed
compact reduction. Jointly smooth at every central chart point. -/
structure Fields (P : HiggsData J) (F : Family E j) where
  a : E → Hol J
  center : a 0 = BeltramiEnergy.center P
  smooth : ∀ i z, z ∈ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
    ContDiffAt ℝ ∞ (fun p : E × ℂ => l ((a p.1).val i p.2)) (0,z)

variable {F : Family E j} (W : Fields P F)

def normValue (M : Partition j) (x : E) := chartEnergy P M (W.a x) (beltrami F x)

/-- The two components of an infinitesimal Higgs deformation visible
to the norm. The remaining connection component is part of the given
semiharmonic triple. -/
def Velocity (v : E) (w : semiharmonicTriples P) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    (direction F v).v i z = (curvePart w).v i z ∧
    Rate (fun t : ℝ => (W.a (t • v)).val i z) (w.val.2.2.val i z)

open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog

theorem varying_dag (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => l (P.dag i p.2 ((W.a p.1).val i p.2))) (0,z) := by
  let B := Module.finBasis ℂ L
  let a := fun p : E × ℂ => (W.a p.1).val i p.2
  have e (p : E × ℂ) : l (P.dag i p.2 (a p)) =
      ∑ k, conj (B.coord k (a p)) * l (P.dag i p.2 (B k)) := by
    conv_lhs => rw [← B.sum_repr (a p)]
    simp only [map_sum,map_smulₛₗ,smul_eq_mul,RingHom.id_apply]
    rfl
  rw [show (fun p : E × ℂ => l (P.dag i p.2 ((W.a p.1).val i p.2))) = _ from funext e]
  refine ContDiffAt.sum fun k _ => ?_
  have hs : SmoothAt (fun _ => B k) z := fun _ => contDiffAt_const
  exact (Complex.conjCLE.contDiff.contDiffAt.comp _ (W.smooth i z hz (B.coord k))).mul
    ((SmoothAt.dag P i hs hz l).comp (f := fun p : E × ℂ => p.2) (0,z) contDiffAt_snd)

theorem varying_density (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ => chartDensity P (W.a p.1) (beltrami F p.1) i p.2)
      (0,z) := by
  have hb : ContDiffAt ℝ ∞ (fun p : E × ℂ => (beltrami F p.1).v i p.2) (0,z) :=
    contDiffAt_const.mul (F.smooth i z hz)
  refine (contDiffAt_const.mul (det_smooth.contDiffAt.comp _ hb)).mul ?_
  let a := fun p : E × ℂ => (W.a p.1).val i p.2
  let B := Module.finBasis ℂ L
  apply Complex.reCLM.contDiff.contDiffAt.comp
    (f := fun p => kill (a p) (P.dag i p.2 (a p))) (0,z)
  rw [show (fun p : E × ℂ => kill (a p) (P.dag i p.2 (a p))) = _
    from funext fun _ => killing_expansion _ _]
  exact ContDiffAt.sum fun k _ => (W.smooth i z hz (B.coord k)).mul
    (varying_dag W i z hz (LieModule.traceForm ℂ L L (B k)))

theorem norm_diff (M : Partition j) :
    DifferentiableAt ℝ (normValue W M) 0 :=
  integrated_diff M (fun i p => chartDensity P (W.a p.1) (beltrami F p.1) i p.2)
    (fun i z hz => (varying_density W i z hz).of_le (by simp))

end Horizontal

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
