import ComplexFiberBundle.Geometry.HodgeVariation.MovingFrameAxis

noncomputable section
open Filter Set Complex
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open BeltramiEnergy
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

def movingDz (ζ μ : ℂ → ℂ) (z : ℂ) :=
  fderiv ℝ ζ z (backward (μ z) 1)

private theorem real_plane_linear (D : ℂ →L[ℝ] ℂ) (x : ℂ) (hx : x ≠ 0)
    (h : D (I * x) = I * D x) (v : ℂ) : D v = v * D 1 := by
  have aux (u : ℂ) : D (u * x) = u * D x := by
    have e (y : ℂ) : u * y = u.re • y + u.im • (I * y) := by
      rw [← Complex.coe_smul,← Complex.coe_smul]
      simp only [smul_eq_mul,← mul_assoc,← add_mul,Complex.re_add_im]
    rw [e,map_add,map_smul,map_smul,h,← e]
  have e := aux x⁻¹
  rw [inv_mul_cancel₀ hx] at e
  rw [e,← mul_assoc,← aux,mul_assoc,inv_mul_cancel₀ hx,mul_one]

theorem movingDz_coframe {ζ μ : ℂ → ℂ} {z : ℂ} (hs : ‖μ z‖ < 1)
    (h : fderiv ℝ ζ z (structureAt (μ z) 1) = I * fderiv ℝ ζ z 1) (v : ℂ) :
    fderiv ℝ ζ z v = coframe (μ z) v * movingDz ζ μ z := by
  let D := (fderiv ℝ ζ z).comp (backward (μ z))
  have hx : coframe (μ z) 1 ≠ 0 := by
    intro he
    have eq := back_forward hs 1
    rw [he,map_zero] at eq
    exact zero_ne_one eq
  have hI : D (I * coframe (μ z) 1) = I * D (coframe (μ z) 1) := by
    simp only [D,ContinuousLinearMap.comp_apply,back_forward hs,← structure_apply,h]
  have e := real_plane_linear D _ hx hI (coframe (μ z) v)
  simp only [D,ContinuousLinearMap.comp_apply,back_forward hs] at e
  exact e

/-- The spatial derivative in the inverse moving coframe is the
holomorphic Wirtinger coefficient. The single axis equation suffices. -/
theorem movingDz_bar {ζ μ : ℂ → ℂ} {z : ℂ} (hd : DifferentiableAt ℝ ζ z)
    (hs : ‖μ z‖ < 1)
    (h : fderiv ℝ ζ z (structureAt (μ z) 1) = I * fderiv ℝ ζ z 1) :
    ScalarBar ζ z (μ z * movingDz ζ μ z) ∧
      ScalarBar (fun w => conj (ζ w)) z (conj (movingDz ζ μ z)) := by
  have h₁ := movingDz_coframe (μ:=μ) hs h 1
  have h₂ := movingDz_coframe (μ:=μ) hs h I
  simp only [coframe_apply,map_one,conj_I] at h₁ h₂
  constructor
  · refine ⟨_,hd.hasFDerivAt,?_⟩
    rw [h₁,h₂]
    ring
  · refine ⟨_,Complex.conjCLE.hasFDerivAt.comp z hd.hasFDerivAt,?_⟩
    change conj (fderiv ℝ ζ z I) = I * (conj (fderiv ℝ ζ z 1) - _)
    rw [h₁,h₂]
    simp only [map_mul,map_add,map_neg,conj_I,map_one]
    ring

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
