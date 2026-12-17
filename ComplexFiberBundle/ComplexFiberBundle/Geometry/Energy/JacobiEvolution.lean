import ComplexFiberBundle.Geometry.Energy.DirichletIsomonodromy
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


/-- Derivative evaluated by scalar tests. -/
def Velocity (f : ℝ → M) (u : M) (t : ℝ) : Prop :=
  ∀ l : M →ₗ[ℂ] ℂ, HasDerivAt (fun r => l (f r)) (l u) t

theorem Velocity.linear {f : ℝ → M} {u : M} {t : ℝ}
    (h : Velocity f u t) (A : M →ₗ[ℂ] N) : Velocity (fun r => A (f r)) (A u) t :=
  fun l => h (l.comp A)

theorem Velocity.anti {f : ℝ → M} {u : M} {t : ℝ}
    (h : Velocity f u t) (A : M →ₛₗ[starRingEnd ℂ] N) :
    Velocity (fun r => A (f r)) (A u) t := by
  intro l
  let b : M →ₗ[ℂ] ℂ := {
    toFun := fun x => starRingEnd ℂ (l (A x))
    map_add' := by intros; simp only [map_add]
    map_smul' := by intros; simp only [map_smulₛₗ,smul_eq_mul,map_mul,
      starRingEnd_self_apply,RingHom.id_apply] }
  have e := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h b)
  change HasDerivAt (fun t => starRingEnd ℂ (starRingEnd ℂ (l (A (f t)))))
    (starRingEnd ℂ (starRingEnd ℂ (l (A u)))) t at e
  simpa only [starRingEnd_self_apply] using e

theorem Velocity.bilinear [FiniteDimensional ℂ M] {f : ℝ → M} {g : ℝ → N}
    {u : M} {w : N} {t : ℝ} (h : Velocity f u t) (k : Velocity g w t)
    (a : M →ₗ[ℂ] N →ₗ[ℂ] Z) :
    Velocity (fun t => a (f t) (g t)) (a u (g t) + a (f t) w) t := by
  intro l
  let b := Module.finBasis ℂ M
  have ex (x : M) (y : N) :
      l (a x y) = ∑ i, b.coord i x * l (a (b i) y) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rfl
  have H := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (h (b.coord i)).mul (k (l.comp (a (b i)))))
  rw [show (fun t => l (a (f t) (g t))) = _ from funext (fun t => ex (f t) (g t)),
    map_add,ex u,ex (f t)]
  simpa only [Finset.sum_add_distrib,LinearMap.comp_apply,Pi.mul_apply] using H

abbrev Col (M : Type*) [AddCommGroup M] [Module ℂ M] := Fin (Module.finrank ℂ M) → ℂ

variable [FiniteDimensional ℂ M]

def coord (M : Type*) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] :
    M ≃ₗ[ℂ] Col M := (Module.finBasis ℂ M).equivFun

def op (A : Module.End ℂ M) : Col M →L[ℝ] Col M :=
  (LinearMap.toContinuousLinearMap ((coord M).conj A)).restrictScalars ℝ

theorem op_eval (A : Module.End ℂ M) (x : M) :
    op A (coord M x) = coord M (A x) := by
  change coord M (A ((coord M).symm (coord M x))) = _
  rw [LinearEquiv.symm_apply_apply]

def solve (A : Module.End ℂ M) (x : M) (t : ℝ) :=
  (coord M).symm ((NormedSpace.exp (t • op A)) (coord M x))

theorem initial (A : Module.End ℂ M) (x : M) : solve A x 0 = x := by
  rw [solve,zero_smul ℝ (op A),NormedSpace.exp_zero,one_apply_eq_self,LinearEquiv.symm_apply_apply]

theorem velocity_coord {f : ℝ → M} {u : M} {t : ℝ} :
    Velocity f u t ↔ HasDerivAt (fun t => coord M (f t)) (coord M u) t := by
  constructor
  · intro h
    apply hasDerivAt_pi.mpr
    exact fun i => h ((Module.finBasis ℂ M).coord i)
  · intro h l
    let l' := (l.comp (coord M).symm.toLinearMap).toContinuousLinearMap.restrictScalars ℝ
    have h' := l'.hasFDerivAt.comp_hasDerivAt t h
    change HasDerivAt (fun r => l ((coord M).symm (coord M (f r))))
      (l ((coord M).symm (coord M u))) t at h'
    simpa only [LinearEquiv.symm_apply_apply] using h'

theorem velocity (A : Module.End ℂ M) (x : M) (t : ℝ) :
    Velocity (solve A x) (A (solve A x t)) t := by
  rw [velocity_coord,← op_eval]
  simp only [solve,LinearEquiv.apply_symm_apply]
  have h := (hasDerivAt_exp_smul_const' (op A) t).clm_apply (hasDerivAt_const t (coord M x))
  simpa only [mul_apply_eq_comp,map_zero,add_zero] using h

theorem unique {A : Module.End ℂ M} {f : ℝ → M}
    (h : ∀ r, Velocity f (A (f r)) r) (t : ℝ) : f t = solve A (f 0) t := by
  let u (r : ℝ) := (NormedSpace.exp ((t-r) • op A)) (coord M (f r))
  have hd (r : ℝ) : HasDerivAt u 0 r := by
    have hr := (hasDerivAt_exp_smul_const (op A) (t-r)).scomp r
      ((hasDerivAt_id' r).const_sub t)
    have hf := velocity_coord.mp (h r)
    rw [← op_eval] at hf
    have hx := hr.clm_apply hf
    apply hx.congr_deriv
    simp
  have he := is_const_of_deriv_eq_zero (f := u)
    (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) t 0
  apply (coord M).injective
  simpa only [u,solve,sub_self,sub_zero,zero_smul ℝ (op A),NormedSpace.exp_zero,
    one_apply_eq_self,LinearEquiv.apply_symm_apply] using he

theorem natural [FiniteDimensional ℂ N] {A : Module.End ℂ M} {B : Module.End ℂ N}
    (g : M →ₗ[ℂ] N) (h : ∀ x, g (A x) = B (g x)) (x : M) (t : ℝ) :
    g (solve A x t) = solve B (g x) t := by
  have hh : ∀ r, Velocity (fun r => g (solve A x r)) (B (g (solve A x r))) r := by
    intro r
    rw [← h]
    exact (velocity A x r).linear g
  simpa only [initial] using unique hh t

end Evolution
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
