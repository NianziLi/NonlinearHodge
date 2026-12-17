import ComplexFiberBundle.Geometry.Energy.HiggsParameterRate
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

def linearFields (w : semiharmonicTriples P) : Fields P (line (curvePart w)) where
  a := coefficient w
  center := by simp [coefficient]
  smooth := by
    intro i z hz l
    simp only [coefficient,Submodule.coe_add,Submodule.coe_smul,Pi.add_apply,Pi.smul_apply,
      map_add,map_smul,smul_eq_mul]
    exact (((center P).property.2.1 i z hz l).comp (f := fun p : ℝ × ℂ => p.2)
      (0,z) contDiffAt_snd).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp (0,z) contDiffAt_fst).mul
        ((w.val.2.2.property.2.1 i z hz l).comp (f := fun p : ℝ × ℂ => p.2)
          (0,z) contDiffAt_snd))

theorem linear_velocity (w : semiharmonicTriples P) : Velocity (linearFields w) 1 w := by
  intro i z hz
  constructor
  · have h := speed_line (line (curvePart w)) 1 hz
    simp only [line,scaleBeltrami,smul_eq_mul,mul_one] at h
    apply h.unique
    simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const ((curvePart w).v i z)
  · intro l
    simp only [linearFields,coefficient,Submodule.coe_add,Submodule.coe_smul,
      Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,mul_one]
    simpa only [ofRealCLM_apply,ofReal_one,one_mul] using
      ((ofRealCLM.hasDerivAt (x := 0)).mul_const (l (w.val.2.2.val i z))).const_add
        (l ((center P).val i z))

variable [CompactSpace X] [T2Space X] (C : HitchinConnection P D)

theorem along_fields (M : Partition j) (h : Velocity W v w) :
    HasDerivAt (fun t : ℝ => normValue W M (t • v)) (quotientSlope C M (tangentClass C w)) 0 := by
  rw [quotientSlope_class]
  apply M.germDeriv (f := fun i p =>
    chartDensity P (W.a (p.1 • v)) (beltrami F (p.1 • v)) i p.2)
    _ (chart_rate C h)
  intro i z hz
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => (p.1 • v,p.2)) (0,z) :=
    (contDiffAt_fst.smul contDiffAt_const).prodMk contDiffAt_snd
  have hc : ContDiffAt ℝ ∞ (fun p : E × ℂ =>
      chartDensity P (W.a p.1) (beltrami F p.1) i p.2) (((0:ℝ) • v),z) := by
    simpa using varying_density W i z hz
  exact (hc.comp (0,z) hd).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)

theorem fields_fderiv (M : Partition j) (h : Velocity W v w) :
    fderiv ℝ (normValue W M) 0 v = quotientSlope C M (tangentClass C w) := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hf : HasFDerivAt (normValue W M) (fderiv ℝ (normValue W M) 0) ((0:ℝ) • v) :=
    by rw [zero_smul]; exact (norm_diff W M).hasFDerivAt
  have hr : HasDerivAt (fun t : ℝ => normValue W M (t • v))
      (fderiv ℝ (normValue W M) 0 v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • v) (l := normValue W M)
      (l' := fderiv ℝ (normValue W M) 0) 0 hf hv
  exact hr.unique (along_fields C M h)

end Horizontal

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
