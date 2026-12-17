import ComplexFiberBundle.Geometry.Energy.SmoothHiggsParameters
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
  {F : Family E j} {W : Fields P F} {w : semiharmonicTriples P} {v : E}

theorem cross_rate (C : HitchinConnection P D) (hw : Velocity W v w)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    HasDerivAt (fun t : ℝ => normCross P (W.a (t • v)) (W.a (t • v)) i z)
      (2 * normCross P (center P) w.val.2.2 i z) 0 := by
  have r := (hw i z hz).2
  have h := r.bilinear (r.anti (P.dag i z).toLinearMap) (LieModule.traceForm ℂ L L)
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h).congr_deriv ?_
  rw [zero_smul,W.center]
  change (kill (w.val.2.2.val i z) (P.dag i z ((center P).val i z)) +
    kill ((center P).val i z) (P.dag i z (w.val.2.2.val i z))).re = _
  rw [add_re,← normCross,← normCross,cross_symm C _ _ i z hz,two_mul]

theorem determinant_rate (F : Family E j) (v : E)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    HasDerivAt (fun t : ℝ => det ((beltrami F (t • v)).v i z)) 0 0 := by
  let f := fun t : ℝ => det ((beltrami F (t • v)).v i z)
  have hd : DifferentiableAt ℝ f 0 := det_smooth.differentiable (by simp) _ |>.comp
    (f := fun t : ℝ => (beltrami F (t • v)).v i z) 0
    ((speed_line F v hz).const_mul _).differentiableAt
  have hm : IsLocalMax f 0 := by
    filter_upwards with t
    change f t ≤ f 0
    simp [f,beltrami,scaleBeltrami,F.center i z hz,det]
    exact mul_nonneg (normSq_nonneg _) (normSq_nonneg _)
  exact hd.hasDerivAt.congr_deriv (hm.hasDerivAt_eq_zero hd.hasDerivAt)

theorem chart_rate (C : HitchinConnection P D) (hw : Velocity W v w)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    HasDerivAt (fun t : ℝ => chartDensity P (W.a (t • v)) (beltrami F (t • v)) i z)
      (normSlope P w.val.2.2 i z) 0 := by
  refine (((determinant_rate F v i z hz).const_mul 2).mul (cross_rate C hw i z hz)).congr_deriv ?_
  simp [beltrami,scaleBeltrami,F.center i z hz,det,normSlope,normCross,BeltramiEnergy.center]
  ring

end Horizontal

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
