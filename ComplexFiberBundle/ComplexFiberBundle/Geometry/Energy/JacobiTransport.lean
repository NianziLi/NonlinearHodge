import ComplexFiberBundle.Geometry.Energy.AdjointJacobiExponential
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


theorem Velocity.sub {f g : ℝ → M} {x y : M} {t : ℝ}
    (h : Velocity f x t) (k : Velocity g y t) :
    Velocity (fun r => f r - g r) (x-y) t := by
  intro l
  simp only [map_sub]
  exact (h l).sub (k l)

theorem Velocity.const (a : M) (t : ℝ) : Velocity (fun _ => a) 0 t := by
  intro l
  rw [map_zero]
  exact hasDerivAt_const t _

theorem Velocity.eq {f : ℝ → M} {x y : M} {t : ℝ} (h : Velocity f x t) (e : x = y) :
    Velocity f y t := e ▸ h

theorem Velocity.lie {f g : ℝ → L} {x y : L} {t : ℝ}
    (h : Velocity f x t) (k : Velocity g y t) :
    Velocity (fun r => ⁅f r,g r⁆) (⁅x,g t⁆ + ⁅f t,y⁆) t := h.bilinear k (bracketLin L)

variable [FiniteDimensional ℂ M]

def piece (l : M →ₗ[ℂ] ℂ) : M →ₗ[ℂ] Module.End ℂ M where
  toFun := l.smulRight
  map_add' x y := by ext v; simp [smul_add]
  map_smul' c x := by
    ext v
    exact smul_comm (l v) c x

theorem test_end (A : Module.End ℂ M) :
    A = ∑ k, piece ((Module.finBasis ℂ M).coord k) (A (Module.finBasis ℂ M k)) := by
  ext x
  simp only [LinearMap.sum_apply,piece,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smulRight_apply]
  simpa only [map_sum,map_smul,Module.Basis.coord_apply] using
    (congrArg A ((Module.finBasis ℂ M).sum_repr x)).symm

theorem end_velocity {f : ℝ → Module.End ℂ M} {u : Module.End ℂ M} {t : ℝ}
    (h : ∀ x, Velocity (fun r => f r x) (u x) t) : Velocity f u t := by
  intro l
  let b := Module.finBasis ℂ M
  have hh := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    h (b i) (l.comp (piece (b.coord i)))
  rw [show (fun r => l (f r)) = _ from funext fun r => congrArg l (test_end (f r)),
    test_end u,map_sum]
  simpa only [map_sum,b,LinearMap.comp_apply] using hh

theorem evolve_velocity (A : Module.End ℂ M) (t : ℝ) :
    Velocity (evolve A) (A * evolve A t) t :=
  end_velocity fun x => velocity A x t

theorem transported {f : ℝ → M} {x : M} {t : ℝ} (A : Module.End ℂ M)
    (h : Velocity f x t) :
    Velocity (fun r => evolve A r (f r)) (evolve A t (A (f t) + x)) t := by
  rw [map_add,← commute]
  exact (evolve_velocity A t).bilinear h LinearMap.id

theorem unique_inhomogeneous {A : Module.End ℂ M} {f g : ℝ → M}
    (h₀ : f 0 = g 0) {b : ℝ → M}
    (hf : ∀ t, Velocity f (A (f t) + b t) t)
    (hg : ∀ t, Velocity g (A (g t) + b t) t) : f = g := by
  have h (t : ℝ) : Velocity (fun r => f r - g r) (A (f t - g t)) t :=
    ((hf t).sub (hg t)).eq (by rw [add_sub_add_right_eq_sub,map_sub])
  funext t
  have ht := unique h t
  simpa only [h₀,sub_self,solve,map_zero,sub_eq_zero] using ht

theorem first_order {A : Module.End ℂ M} {f g : ℝ → M}
    (hf : ∀ t, Velocity f (g t) t)
    (hg : ∀ t, Velocity g (A (A (f t))) t) (t : ℝ) :
    Velocity (fun r => evolve A r (f r) + evolve A r (f r) - f 0)
      (A (evolve A t (f t) + evolve A t (f t) - f 0) +
       A (evolve A t (f t) + evolve A t (f t) - f 0) + (g 0 + g 0)) t := by
  let k := fun r => evolve A r (g r - A (f r))
  have hk (r : ℝ) : Velocity k 0 r := by
    refine (transported A ((hg r).sub ((hf r).linear A))).eq ?_
    rw [map_sub,sub_add_sub_cancel,sub_self,map_zero]
  have hc := is_const_of_deriv_eq_zero
    (f := fun r => coord M (k r))
    (fun r => (velocity_coord.mp (hk r)).differentiableAt)
    (fun r => by rw [(velocity_coord.mp (hk r)).deriv,map_zero]) t 0
  have he := (coord M).injective hc
  simp only [k,evolve_zero,map_sub] at he
  have htr := transported A (hf t)
  refine ((htr.add htr).sub (Velocity.const _ t)).eq ?_
  rw [map_add,map_sub,map_add,commute,eq_add_of_sub_eq he]
  abel

end Evolution
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
