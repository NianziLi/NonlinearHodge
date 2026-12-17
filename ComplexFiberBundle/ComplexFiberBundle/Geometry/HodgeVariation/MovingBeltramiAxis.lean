import ComplexFiberBundle.Geometry.HodgeVariation.SliceMotionSpeed
import ComplexFiberBundle.Geometry.Energy.PartialEnergy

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

variable {U M E : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Arcs in the moving coframe and their linear approximations yield
the same derivative of the complex structure. -/
theorem structure_arc {f : ℝ → ℂ} {v : ℂ} (h : HasDerivAt f v 0) (h₀ : f 0 = 0) :
    HasDerivAt (fun t => structureAt (higgsFactor * f t) 1) v 0 := by
  let J := fun z : ℂ => structureAt z 1
  have hd : DifferentiableAt ℝ J 0 :=
    ((structure_smooth 0 1 (by simp)).comp (f := fun z : ℂ => (z,1)) 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have aux {g : ℝ → ℂ} (hg : HasDerivAt g (higgsFactor * v) 0) (hz : g 0 = 0) :
      HasDerivAt (fun t => J (g t)) (fderiv ℝ J 0 (higgsFactor * v)) 0 := by
    have hd' : HasFDerivAt J (fderiv ℝ J 0) (g 0) := by rw [hz]; exact hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0:ℝ) hg
  have hb : HasDerivAt (fun t : ℝ => (t:ℂ) * higgsFactor * v) (higgsFactor * v) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const higgsFactor).mul_const v
  apply (aux (h.const_mul higgsFactor) (by simp [h₀])).congr_deriv
  simpa using (aux hb (by simp)).unique (structure_speed v 1)

theorem moving_axis (A : SliceMotion j U)
    {γ : ℝ → U} {a : U} (h₀ : γ 0 = 0) (h : HasDerivAt γ a 0)
    {f : ℝ → ℂ} {v : ℂ} (hf : HasDerivAt f v 0) (h0 : f 0 = 0)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    HasDerivAt (fun t => A.spatial i (γ t,z) (structureAt (higgsFactor * f t) 1))
      (fderiv ℝ ((A.velocity a).v i) z I + v) 0 := by
  let F : U × ℂ → ℂ := fun p => A.spatial i (p.1,z) p.2
  let B : ℝ → ℂ := fun t => structureAt (higgsFactor * f t) 1
  have hB : B 0 = I := by simp [B,h0,structure_zero]
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ (A.localMap i)) (0,z) :=
    (A.sm i z hz).fderiv_right (by simp)
  have hd : ContDiffAt ℝ ∞ F (0,I) :=
    (h₁.comp (f := fun p : U × ℂ => (p.1,z)) (0,I)
      (contDiffAt_fst.prodMk contDiffAt_const)).clm_apply
        (contDiffAt_const.prodMk contDiffAt_snd)
  refine splitting_rate F h₀ h hB (structure_arc hf h0) (hd.differentiableAt (by simp))
    (A.spatial_derivative i z hz I h₀ h) ?_
  exact (structure_arc hf h0).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => A.spatial_base i z hz _)

/-- A moving marking contributes a Dolbeault coboundary. -/
def correctionField (V : TangentField j) : TangentField j where
  v i z := (2 * I) * V.v i z
  smooth i z hz := contDiffAt_const.mul (V.smooth i z hz)
  law i k x hi hk := by
    rw [mul_left_comm (j.jac i k x) (2 * I),V.law i k x hi hk]

theorem correction_field_bar (V : TangentField j) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (u v : ℂ)
    (h : u + I * fderiv ℝ (V.v i) z 1 = fderiv ℝ (V.v i) z I + v) :
    ScalarBar ((correctionField V).v i) z (v - u) := by
  have hd := ((V.smooth i z hz).differentiableAt (by simp)).hasFDerivAt
  refine ⟨_,hd.const_mul (2 * I),?_⟩
  simp only [smul_apply,smul_eq_mul]
  linear_combination (-2 * I) * h

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
