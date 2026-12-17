import ComplexFiberBundle.Geometry.Energy.PhysicalHarmonicPullback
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

namespace Dirichlet
open BeltramiEnergy Set


namespace Parametric
open Reduction Reduction.Harmonic MetricJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (R : HiggsData J) (a : Hol J) (b : BeltramiRep j)

/-- The coefficient of the (1,0) Higgs form in the moving coframe. -/
def moving (hb : small b) : Hol J := by
  refine ⟨fun i z => higgsFactor⁻¹ • (det (b.v i z) : ℂ)⁻¹ •
    (a.val i z - conj (b.v i z) • R.dag i z (a.val i z)),?_,?_,?_⟩
  · intro i z hz
    simp [a.property.1 i z hz]
  · intro i z hz l
    have h := b.smooth i z hz
    have hd : ContDiffAt ℝ ∞ (fun w => (det (b.v i w) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (det_smooth.contDiffAt.comp z h)
    have hn : (det (b.v i z) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (det_pos (hb i z hz)).ne'
    simp only [map_smul,map_sub,smul_eq_mul]
    exact contDiffAt_const.mul ((hd.inv hn).mul
      ((a.property.2.1 i z hz l).sub ((Complex.conjCLE.contDiff.contDiffAt.comp z h).mul
        ((barStar R a).property.2.1 i z hz l))))
  · intro i k x hi hk
    have he : det (b.v i (j.e i x)) = det (b.v k (j.e k x)) := by
      simp only [det,normSq_eq_norm_sq,norm_change b i k x hi hk]
    have hl := congrArg (starRingEnd ℂ) (b.law i k x hi hk)
    rw [map_mul,map_mul,conj_conj] at hl
    simp only [he,id_eq,a.property.2.2 i k x hi hk,
      map_smulₛₗ (R.dag i (j.e i x)),dag_glue R i k x hi hk,
      map_sub (J.g i k x),map_smul (J.g i k x),smul_sub,smul_smul]
    rw [mul_comm (conj (b.v i (j.e i x))) (conj (j.jac i k x)),hl]
    module

omit [FiniteDimensional ℂ L] in
private theorem split_backward (q r : L) (b v : ℂ) :
    splitCoeff ((det b : ℂ)⁻¹ • (q - conj b • r))
      ((det b : ℂ)⁻¹ • (r - b • q)) v =
      splitCoeff q r (backward b v) := by
  simp only [splitCoeff,backward_apply,map_mul,map_inv₀,conj_ofReal,map_sub,conj_conj]
  module

theorem moving_real (hb : small b) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : ℂ) :
    realField R (moving R a b hb) b i z v = realForm R a i z v := by
  have hc : higgsFactor ≠ 0 := by simp [higgsFactor]
  let q := (det (b.v i z) : ℂ)⁻¹ • (a.val i z - conj (b.v i z) • R.dag i z (a.val i z))
  have h : realField R (moving R a b hb) b i z v =
      splitCoeff q (R.dag i z q) (coframe (b.v i z) v) := by
    change higgsFactor • (coframe (b.v i z) v • higgsFactor⁻¹ • q -
      R.dag i z (coframe (b.v i z) v • higgsFactor⁻¹ • q)) = _
    simp only [splitCoeff,map_smulₛₗ,map_inv₀,starFactor,inv_neg,neg_smul,smul_neg,
      smul_add,sub_neg_eq_add]
    rw [smul_comm higgsFactor,smul_inv_smul₀ hc,smul_comm higgsFactor,smul_inv_smul₀ hc]
  rw [h]
  dsimp only [q]
  rw [map_smulₛₗ,map_inv₀,conj_ofReal,map_sub,map_smulₛₗ,conj_conj,dag_square,
    split_backward,back_forward (hb i z hz)]
  rfl

theorem energy_chart (M : Partition j) (m : BeltramiRep j) (t : ℝ) (ht : admissible m t) :
    let c := scaleBeltrami ((t:ℂ) * higgsFactor) m
    ∃ h : small c, energy R M m a t = chartEnergy R M (moving R a c h) c := by
  intro c
  have h : small c := fun i z hz => lt_of_le_of_lt (ht i z hz) (by norm_num)
  refine ⟨h,M.congr_density ?_⟩
  intro i z hz
  rw [density_is_wedge _ _ _ h i z hz,funext (moving_real R a c h i z hz)]
  rfl

end Parametric
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
