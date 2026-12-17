import ComplexFiberBundle.Geometry.Energy.JointTrialDensity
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

variable (F : Family E j)

theorem structure_velocity (x : E) {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) (v : ℂ) :
    HasDerivAt (fun t : ℝ =>
      structureAt (((1:ℝ):ℂ)*higgsFactor*(F.m (t • x)).v i z) v)
      ((direction F x).v i z * conj v) 0 := by
  let f := fun b => structureAt b v
  let m := (direction F x).v i z
  have h : DifferentiableAt ℝ f (0:ℂ) :=
    ((structure_smooth 0 v (by simp)).comp (f := fun b => (b,v)) (0:ℂ)
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have h₁ : HasDerivAt (fun t : ℝ => (t:ℂ)*higgsFactor*m) (higgsFactor*m) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const higgsFactor).mul_const m
  have h₂ : HasDerivAt (fun t : ℝ => ((1:ℝ):ℂ)*higgsFactor*(F.m (t • x)).v i z)
      (higgsFactor*m) 0 := by
    rw [ofReal_one,one_mul]
    exact (speed_line F x hz).const_mul _
  have hh {g : ℝ → ℂ} (hd : HasDerivAt g (higgsFactor*m) 0) (he : g 0 = 0) :
      HasDerivAt (fun t => f (g t)) (fderiv ℝ f 0 (higgsFactor*m)) 0 := by
    have hf : HasFDerivAt f (fderiv ℝ f 0) (g 0) := by rw [he]; exact h.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hd
  have he := (hh h₁ (by simp)).unique (structure_speed m v)
  exact (hh h₂ (by simp [F.center i z hz])).congr_deriv he

theorem density_velocity (C : HitchinConnection P D) (x : E)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    HasDerivAt (fun t : ℝ => density P (central P) (F.m (t • x)) 1 i z)
      (baseArea P (baseForm (direction F x)) i z + flatArea P 0 i z) 0 := by
  let f := realForm P (central P) i z
  let g := fun t : ℝ => fun v => f (structureAt (((1:ℝ):ℂ)*higgsFactor*(F.m (t • x)).v i z) v)
  refine wedge_variation C i z hz 0 0 ((direction F x).v i z) (fun _ => f) g
    (fun _ => rfl) (fun v => ?_) (fun v => ?_) (fun v => ?_)
  · simp [g,F.center i z hz,structure_zero]
  · simp only [splitCoeff,smul_zero,add_zero]
    exact Rate.const _
  · intro l
    have h := structure_velocity F x hz v
    simp only [g,f,realForm,central,splitCoeff,map_smul,map_add,smul_eq_mul,smul_zero,
      zero_add]
    exact (h.mul_const _).add
      ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h).mul_const _)

theorem germ_velocity [CompactSpace X] [T2Space X] (C : HitchinConnection P D)
    (M : Partition j) (x : E) :
    HasDerivAt (fun t : ℝ => energy P M (F.m (t • x)) (central P) 1)
      (infinitesimalEnergy C (baseEquiv j (classOf (direction F x)),0)) 0 := by
  rw [infinitesimalEnergy_eq C M,← (exactForms P).mkQ.map_zero,productDifferential_form]
  apply M.germDeriv
    (f := fun i p => density P (central P) (F.m (p.1 • x)) 1 i p.2)
    _ (density_velocity F C x)
  intro i z hz
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => (p.1 • x,p.2)) (0,z) :=
    (contDiffAt_fst.smul contDiffAt_const).prodMk contDiffAt_snd
  have h := joint_density P (central P) F 1 i z hz
  have hc : ContDiffAt ℝ ∞ (fun p : E × ℂ => density P (central P) (F.m p.1) 1 i p.2)
      (((0:ℝ) • x),z) := by simpa using h
  exact (hc.comp (0,z) hd).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)

end Parametric
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
