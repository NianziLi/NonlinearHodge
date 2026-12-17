import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalAdjointFrames
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter
open scoped Topology ComplexConjugate ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open Complex LieAlgebra
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open private barred_iff derivative_bracket from ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
open private barPair vectorBarExists barValue barTimes barFiniteSum from
  ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage

def planeDerivative (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • Complex.conjCLE.toContinuousLinearMap

theorem planeDerivative_apply (a b v : ℂ) : planeDerivative a b v = a*v + b*conj v := rfl

/-- The two mixed derivatives coincide under pointwise differentiability
of the first derivative and differentiability on a neighborhood. -/
theorem mixed_plane {f h g : ℂ → ℂ} {z a b : ℂ}
    (hF : ∀ᶠ w in 𝓝 z, HasFDerivAt f (planeDerivative (h w) (g w)) w)
    (ha : ScalarBar h z a) (hb : ScalarBar (fun w => conj (g w)) z (conj b)) : a = b := by
  obtain ⟨A,hA,hI⟩ := ha
  have hg : DifferentiableAt ℝ g z := by
    have ht := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hb.choose_spec.1
    have he : Complex.conjCLE.toContinuousLinearMap ∘ (fun w => conj (g w)) = g := by
      funext w
      exact starRingEnd_self_apply (g w)
    rw [he] at ht
    exact ht.differentiableAt
  let D := fderiv ℝ g z
  have hD : HasFDerivAt g D z := hg.hasFDerivAt
  have hd := (barred_iff hD).mp hb
  have hx := (hA.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
    (hD.smul_const Complex.conjCLE.toContinuousLinearMap)
  have hs := second_derivative_symmetric_of_eventually_of_real hF hx I 1
  change A I * 1 + D I * conj 1 = A 1 * I + D 1 * conj I at hs
  rw [hI,hd,map_one (starRingEnd ℂ),conj_I] at hs
  apply mul_left_cancel₀ I_ne_zero
  linear_combination -hs/2

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {z : ℂ} {f g h : ℂ → L} {a b : L}

def PlaneParts (f : ℂ → L) (z : ℂ) (p q : L) : Prop :=
  ∀ l : L →ₗ[ℂ] ℂ, HasFDerivAt (fun w => l (f w)) (planeDerivative (l p) (l q)) z

theorem PlaneParts.bar (hf : PlaneParts f z a b) : DbarAt f z b := by
  intro l
  refine ⟨_,hf l,?_⟩
  rw [planeDerivative_apply,planeDerivative_apply,conj_I,map_one]
  ring

theorem PlaneParts.dz (hf : PlaneParts f z a b) : DzAt f z a := by
  intro l
  apply (barred_iff (hf l)).mpr
  rw [planeDerivative_apply,planeDerivative_apply,conj_I,map_one]
  ring

variable [FiniteDimensional ℂ L]

theorem mixed_parts (hF : ∀ᶠ w in 𝓝 z, PlaneParts f w (h w) (g w))
    (ha : DbarAt h z a) (hb : DzAt g z b) : a = b := by
  apply (Module.finBasis ℂ L).repr.injective
  ext k
  let l := (Module.finBasis ℂ L).coord k
  exact mixed_plane (f := fun w => l (f w)) (h := fun w => l (h w)) (g := fun w => l (g w))
    (hF.mono fun w hw => hw l) (ha l) (hb l)

theorem dz_bracket (hf : DzAt f z a) (hg : DzAt g z b) :
    DzAt (fun w => ⁅f w,g w⁆) z (⁅a,g z⁆ + ⁅f z,b⁆) := by
  intro l
  let e := Module.finBasis ℂ L
  have hs (u v : L) : (∑ k, conj (e.coord k v) * conj (l ⁅u,e k⁆)) = conj (l ⁅u,v⁆) := by
    have he := congrArg (fun x => conj (l ⁅u,x⁆)) (show (∑ k, e.coord k v • e k) = v from e.sum_repr v)
    simpa only [lie_sum,lie_smul,map_sum,map_smul,smul_eq_mul,map_mul] using he
  have hh := barFiniteSum Finset.univ
    (fun k w => conj (e.coord k (g w)) * conj (l ⁅f w,e k⁆)) z
    (fun k => conj (e.coord k b) * conj (l ⁅f z,e k⁆) +
      conj (e.coord k (g z)) * conj (l ⁅a,e k⁆))
    (fun k => barTimes (hg (e.coord k)) (hf (l.comp ((bracketLin L).flip (e k)))))
  simp only [Finset.sum_add_distrib,hs] at hh
  simp only [map_add]
  rwa [add_comm] at hh

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end