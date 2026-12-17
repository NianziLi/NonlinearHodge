import ComplexFiberBundle.Geometry.Energy.JacobiEvolution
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


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Smooth (f : E → M) (z : E) :=
  ∀ l : M →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun x => l (f x)) z

theorem Smooth.linear {f : E → M} {z : E} (h : Smooth f z) (A : M →ₗ[ℂ] N) :
    Smooth (fun x => A (f x)) z := fun l => h (l.comp A)

theorem Smooth.add {f g : E → M} {z : E} (h : Smooth f z) (k : Smooth g z) :
    Smooth (fun x => f x + g x) z := by
  intro l
  simp only [map_add]
  exact (h l).add (k l)

theorem Smooth.prod {f : E → M} {g : E → N} {z : E} (h : Smooth f z) (k : Smooth g z) :
    Smooth (fun x => (f x,g x)) z := by
  have e := (h.linear (LinearMap.inl ℂ M N)).add (k.linear (LinearMap.inr ℂ M N))
  simpa only [LinearMap.inl_apply,LinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add] using e

theorem Smooth.bilinear [FiniteDimensional ℂ M] {f : E → M} {g : E → N} {z : E}
    (h : Smooth f z) (k : Smooth g z) (a : M →ₗ[ℂ] N →ₗ[ℂ] Z) :
    Smooth (fun x => a (f x) (g x)) z := by
  intro l
  let b := Module.finBasis ℂ M
  have ex (x : M) (y : N) :
      l (a x y) = ∑ i, b.coord i x * l (a (b i) y) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rfl
  rw [show (fun x => l (a (f x) (g x))) = _ from funext fun x => ex (f x) (g x)]
  exact ContDiffAt.sum fun i _ => (h (b.coord i)).mul (k (l.comp (a (b i))))

variable [FiniteDimensional ℂ M]

theorem smooth_operator {A : E → Module.End ℂ M} {z : E} (h : Smooth A z) :
    ContDiffAt ℝ ∞ (fun x => op (A x)) z := by
  let b := Module.finBasis ℂ (Module.End ℂ M)
  have ex (F : Module.End ℂ M) : op F = ∑ k, b.coord k F • op (b k) := by
    ext v : 1
    obtain ⟨x,rfl⟩ := (coord M).surjective v
    rw [op_eval,sum_apply]
    conv_lhs => rw [← b.sum_repr F]
    simp only [map_sum,LinearMap.sum_apply,LinearMap.smul_apply,smul_apply,
      op_eval,map_smul]
    rfl
  rw [show (fun x => op (A x)) = _ from funext fun x => ex (A x)]
  exact ContDiffAt.sum fun i _ => (h (b.coord i)).smul contDiffAt_const

theorem smooth_solve {A : E → Module.End ℂ M} {u : E → M} {r : E → ℝ} {z : E}
    (h : Smooth A z) (k : Smooth u z) (hr : ContDiffAt ℝ ∞ r z) :
    Smooth (fun x => solve (A x) (u x) (r x)) z := by
  intro l
  let a := (l.comp (coord M).symm.toLinearMap).toContinuousLinearMap.restrictScalars ℝ
  have hc : ContDiffAt ℝ ∞ (fun x => coord M (u x)) z :=
    contDiffAt_pi.mpr fun i => k ((Module.finBasis ℂ M).coord i)
  have he : ContDiffAt ℝ ∞ (fun x => NormedSpace.exp (r x • op (A x))) z :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt.comp z (hr.smul (smooth_operator h))
  exact a.contDiff.contDiffAt.comp z (he.clm_apply hc)

end Evolution
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
