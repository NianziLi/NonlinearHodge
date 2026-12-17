import ComplexFiberBundle.Geometry.Energy.GlobalHermitianJacobi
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

namespace Evolution

variable {M N Z : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup Z] [Module ℂ Z]


variable [FiniteDimensional ℂ M]

def evolve (A : Module.End ℂ M) (t : ℝ) : Module.End ℂ M where
  toFun x := solve A x t
  map_add' x y := by simp only [solve,map_add]
  map_smul' c x := by
    let g := c • (1 : Module.End ℂ M)
    have h (v : M) : g (A v) = A (g v) := by simp [g]
    exact (natural g h x t).symm

theorem evolve_zero (A : Module.End ℂ M) (x : M) : evolve A 0 x = x := initial _ _

theorem commute (A : Module.End ℂ M) (x : M) (t : ℝ) :
    A (evolve A t x) = evolve A t (A x) := natural A (fun _ => rfl) x t

theorem evolve_add (A : Module.End ℂ M) (x : M) (t r : ℝ) :
    evolve A (t+r) x = evolve A t (evolve A r x) := by
  have h (u : ℝ) :
      Velocity (fun y => evolve A (y+r) x) (A (evolve A (u+r) x)) u := by
    intro l
    have hu := (velocity A x (u+r) l).scomp u ((hasDerivAt_id' u).add_const r)
    simpa only [one_smul,Function.comp_def] using! hu
  simpa only [zero_add] using! unique h t

theorem scaled (A : Module.End ℂ M) (x : M) (c t : ℝ) :
    evolve ((c:ℂ) • A) t x = evolve A (c*t) x := by
  have h (r : ℝ) :
      Velocity (fun y => evolve A (c*y) x) (((c:ℂ) • A) (evolve A (c*r) x)) r := by
    intro l
    have hu := (velocity A x (c*r) l).scomp r ((hasDerivAt_id' r).const_mul c)
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul]
    simpa only [Function.comp_def,mul_one,Complex.real_smul] using! hu
  simpa only [mul_zero,evolve_zero] using! (unique h t).symm

theorem exp_series (A : Module.End ℂ M) (x : M) (l : M →ₗ[ℂ] ℂ) :
    HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * l ((A ^ n) x)) (l (evolve A 1 x)) := by
  have he (n : ℕ) : (op A ^ n) (coord M x) = coord M ((A ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,op_eval]
  let a := (l.comp (coord M).symm.toLinearMap).toContinuousLinearMap.restrictScalars ℝ
  let b := (ContinuousLinearMap.apply ℝ (Col M) (coord M x))
  have hh := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (op A)).mapL (a.comp b)
  rw [show evolve A 1 x = solve A x 1 from rfl,solve,one_smul]
  have hu : (fun n : ℕ => (n.factorial : ℂ)⁻¹ * l ((A ^ n) x)) =
      (fun n : ℕ => (a.comp b) ((n.factorial : ℝ)⁻¹ • op A ^ n)) := by
    funext n
    rw [map_smul,Complex.real_smul,ofReal_inv,ofReal_natCast]
    change _ = _ * l ((coord M).symm ((op A ^ n) (coord M x)))
    rw [he,LinearEquiv.symm_apply_apply]
  rw [hu]
  exact hh

end Evolution
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
