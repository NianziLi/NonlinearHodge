import ComplexFiberBundle.Geometry.HodgeVariation.ChernVelocity
import Mathlib.Tactic.Module

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open Complex
variable {G Z η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem right_velocity_expand (H : Charts G Z η) (e : η)
    (c : ℂ → G) (z d : ℂ) :
    rightVelocity H e c z d =
      d • rightOne H e c z + conj d • rightBar H e c z := by
  let X : ℂ →L[ℝ] Z := fderiv ℝ (fun w => H.c e (c w * (c z)⁻¹)) z
  have he : d = d.re • (1:ℂ) + d.im • I := by simp [Complex.real_smul]
  have ha : X d = (d.re:ℂ) • X 1 + (d.im:ℂ) • X I := by
    conv_lhs => rw [he]
    rw [map_add,map_smul,map_smul,Complex.coe_smul,Complex.coe_smul]
  have hb : conj d = (d.re:ℂ) - (d.im:ℂ) * I := by
    simpa only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,sub_eq_add_neg]
      using congrArg conj (Complex.re_add_im d).symm
  change X d = d • ((2:ℂ)⁻¹ • (X 1 - I • X I)) +
    conj d • ((2:ℂ)⁻¹ • (X 1 + I • X I))
  rw [ha,hb]
  conv_rhs => lhs; lhs; rw [← Complex.re_add_im d]
  let a := ((d.re:ℂ) + (d.im:ℂ)*I) * (2:ℂ)⁻¹
  let b := ((d.re:ℂ) - (d.im:ℂ)*I) * (2:ℂ)⁻¹
  have h₁ : (d.re:ℂ) = a + b := by unfold a b; ring
  have h₂ : (d.im:ℂ) = (b-a) * I := by
    unfold a b
    linear_combination (d.im:ℂ) * Complex.I_sq
  rw [← mul_smul,← mul_smul ((d.re:ℂ) - (d.im:ℂ)*I)]
  change _ = a • (X 1 - I • X I) + b • (X 1 + I • X I)
  conv_lhs => rw [h₁,h₂]
  module

/-- Both the real velocity and its complex rotation are tangent to the
compact reduction. Their skew parts determine the Chern velocity. -/
theorem chern_skew_equations (H : Charts G Z η) (e : η)
    (c : ℂ → G) (z d : ℂ) (D : Z ≃ₛₗ[starRingEnd ℂ] Z) (w : Z)
    (h₁ : D (w-rightVelocity H e c z d) = -(w-rightVelocity H e c z d))
    (h₂ : D (I • w-rightVelocity H e c z (I*d)) = -(I • w-rightVelocity H e c z (I*d))) :
    w = d • (rightOne H e c z + D (rightBar H e c z)) := by
  let a := rightOne H e c z
  let b := rightBar H e c z
  have e₁ : D w - (conj d • D a + d • D b) = -(w - (d • a + conj d • b)) := by
    rw [right_velocity_expand,map_sub,map_add,map_smulₛₗ,map_smulₛₗ,starRingEnd_self_apply] at h₁
    exact h₁
  have hv : rightVelocity H e c z (I*d) = I • (d • a - conj d • b) := by
    rw [right_velocity_expand,map_mul,Complex.conj_I,neg_mul,neg_smul,smul_sub,
      mul_smul,mul_smul,sub_eq_add_neg]
  have ht : D (I • (w - (d • a - conj d • b))) = -(I • (w - (d • a - conj d • b))) := by
    rw [smul_sub,← hv]
    exact h₂
  have he : D (w - (d • a - conj d • b)) = w - (d • a - conj d • b) := by
    rw [map_smulₛₗ,Complex.conj_I,neg_smul,neg_inj] at ht
    exact (smul_right_injective Z Complex.I_ne_zero) ht
  rw [map_sub,map_sub,map_smulₛₗ,map_smulₛₗ,starRingEnd_self_apply] at he
  change w = d • (a + D b)
  apply (smul_right_injective Z (show (2:ℂ) ≠ 0 from two_ne_zero))
  dsimp only
  rw [two_smul,two_smul,smul_add]
  linear_combination (norm := module) e₁ - he

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end

