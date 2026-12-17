import ComplexFiberBundle.Geometry.Energy.NonlinearBeltramiSpeed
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

variable (F : Family E j) [Nonempty X] (C : HitchinConnection P D)

def fixedTrial (P : HiggsData J) (M : Partition j) (x : E) :=
  energy P M (F.m x) (central P) 1

def envelope (M : Partition j) (x : E) := infimum C M (F.m x) 1

omit [Nonempty X] in
theorem trial_diff (P : HiggsData J) (M : Partition j) :
    DifferentiableAt ℝ (fixedTrial F P M) 0 := integrated_diff M
      (fun i p => density P (central P) (F.m p.1) 1 i p.2)
      (fun i z hz => (joint_density P _ _ _ i z hz).of_le (by simp))

variable [CompactSpace X] [T2Space X]

theorem envelope_jet (M : Partition j) :
    HasFDerivAt (envelope F C M) (fderiv ℝ (fixedTrial F P M) 0) 0 := by
  let g := fun x => M.integral (errorDensity P (F.m x))
  have hg : DifferentiableAt ℝ g 0 := integrated_diff M
    (fun i p => errorDensity P (F.m p.1) i p.2)
    (fun i z hz => (joint_error P F i z hz).of_le (by simp))
  have hz : g 0 = 0 := by
    rw [show g 0 = M.integral (fun _ _ => 0) from M.congr_density
      (f := errorDensity P (F.m 0)) (fun i z h => by simp [errorDensity,F.center i z h])]
    simp [Partition.integral]
  have hb : ∀ᶠ x in 𝓝 0, fixedTrial F P M x - g x ≤ envelope F C M x ∧
      envelope F C M x ≤ fixedTrial F P M x := by
    filter_upwards [uniform_small F] with x hx
    have h := estimates C M hx
    rw [← central_energy,one_pow,one_mul] at h
    exact h
  have hf := trial_diff F P M
  have hm : IsLocalMin g 0 := by
    filter_upwards [hb] with x hx
    change g 0 ≤ g x
    linarith [hx.1,hx.2]
  have hd := hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [hm.fderiv_eq_zero,sub_zero] at hd
  exact squeeze_fderiv hd hf.hasFDerivAt (by simp [hz]) hb

omit [Nonempty X] in
theorem trial_value (M : Partition j) (v : E) :
    fderiv ℝ (fixedTrial F P M) 0 v =
      infinitesimalEnergy C (baseEquiv j (classOf (direction F v)),0) := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have h : HasFDerivAt (fixedTrial F P M) (fderiv ℝ (fixedTrial F P M) 0) ((0:ℝ) • v) :=
    by rw [zero_smul]; exact (trial_diff F P M).hasFDerivAt
  have hr : HasDerivAt (fun t : ℝ => fixedTrial F P M (t • v))
      (fderiv ℝ (fixedTrial F P M) 0 v) 0 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • v) (l := fixedTrial F P M) (l' := fderiv ℝ (fixedTrial F P M) 0) 0 h hv
  exact hr.unique (germ_velocity F C M v)

theorem differential :
    ∃ d : E →L[ℝ] ℝ, (∀ M : Partition j, HasFDerivAt (envelope F C M) d 0) ∧
      ∀ v, d v = infinitesimalEnergy C (baseEquiv j (classOf (direction F v)),0) := by
  obtain ⟨N⟩ := partition_exists j
  refine ⟨fderiv ℝ (fixedTrial F P N) 0,?_,trial_value F C N⟩
  intro M
  have he : fderiv ℝ (fixedTrial F P M) 0 = fderiv ℝ (fixedTrial F P N) 0 := by
    ext v
    rw [trial_value F C M,trial_value F C N]
  rw [← he]
  exact envelope_jet F C M

end Parametric
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
