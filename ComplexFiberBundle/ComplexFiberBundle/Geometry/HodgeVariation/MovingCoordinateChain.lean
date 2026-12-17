import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex LieAlgebra Filter
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open private directional_values commute_scalar from
  ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

private theorem polar_eval {f : ℂ → ℂ} {z a b : ℂ}
    (ha : ScalarBar (fun w => conj (f w)) z (conj a)) (hb : ScalarBar f z b)
    (u : ℂ) : fderiv ℝ f z u = u * a + conj u * b := by
  obtain ⟨e₁,e₂⟩ := directional_values hb ha
  have sr (t : ℝ) (x : ℂ) : t • x = (t:ℂ) * x := Algebra.smul_def t x
  have hu : u.re • (1:ℂ) + u.im • I = u := by
    simp only [sr, mul_one, Complex.re_add_im]
  calc
    _ = fderiv ℝ f z (u.re • (1:ℂ) + u.im • I) := by rw [hu]
    _ = u * a + conj u * b := by
      rw [map_add,map_smul,map_smul,e₁,e₂]
      have hu' := Complex.re_add_im u
      conv_rhs => rw [← hu']
      simp only [sr,map_add,map_mul,conj_ofReal,conj_I]
      ring

omit [FiniteDimensional ℂ L] in
theorem moving_chain {ζ : ℂ → ℂ} {z a b : ℂ} {f : ℂ → L} {u v : L}
    (hb : ScalarBar ζ z b) (ha : ScalarBar (fun w => conj (ζ w)) z (conj a))
    (hu : DzAt f (ζ z) u) (hv : DbarAt f (ζ z) v) :
    DbarAt (fun w => f (ζ w)) z (b • u + conj a • v) := by
  intro l
  have hg := hv l
  have hc := hu l
  have df := hg.choose_spec.1.differentiableAt.hasFDerivAt
  have dζ := hb.choose_spec.1.differentiableAt.hasFDerivAt
  refine ⟨_,df.comp z dζ,?_⟩
  simp only [ContinuousLinearMap.comp_apply,polar_eval hc hg,map_add,map_smul,smul_eq_mul]
  rw [(directional_values hb ha).1,(directional_values hb ha).2]
  simp only [map_mul,map_add,map_sub,conj_I]
  ring

theorem moving_mixed {ζ a b : ℂ → ℂ} {z : ℂ} (hs : ContDiffAt ℝ ∞ ζ z)
    (hb : ∀ᶠ w in 𝓝 z, ScalarBar ζ w (b w))
    (ha : ∀ᶠ w in 𝓝 z, ScalarBar (fun y => conj (ζ y)) w (conj (a w))) :
    ∃ d : ℂ, ScalarBar a z d ∧ ScalarBar (fun w => conj (b w)) z (conj d) := by
  let D := fderiv ℝ ζ
  have hd (v : ℂ) : DifferentiableAt ℝ (fun w => D w v) z :=
    ((hs.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have ds : DifferentiableAt ℝ a z := by
    refine ((((hd 1).sub ((hd I).const_mul I)).mul_const ((2:ℂ)⁻¹)).congr_of_eventuallyEq ?_)
    filter_upwards [ha,hb] with w hw hw'
    change a w = (D w 1 - I * D w I) * (2:ℂ)⁻¹
    rw [← div_eq_mul_inv]
    unfold D
    rw [(directional_values hw' hw).1,(directional_values hw' hw).2]
    linear_combination (a w - b w) * I_mul_I / 2
  have dt : DifferentiableAt ℝ b z := by
    refine ((hd 1).sub ds).congr_of_eventuallyEq ?_
    filter_upwards [ha,hb] with w hw hw'
    change b w = D w 1 - a w
    rw [show D w 1 = a w + b w from (directional_values hw' hw).1,add_sub_cancel_left]
  let E := fderiv ℝ a z
  have h : ScalarBar a z ((E 1 + I * E I) / 2) := by
    refine ⟨E,ds.hasFDerivAt,?_⟩
    linear_combination (E I) * I_mul_I
  exact ⟨_,h,commute_scalar hs dt hb ha h⟩

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
