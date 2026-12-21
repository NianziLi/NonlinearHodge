import NonlinearBKNMorphism.Geometry.HodgeVariation.LineCurvatureOperators
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CauchyReproducing
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter MeasureTheory Complex
open scoped ComplexConjugate Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.CauchyTransform
namespace ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature

set_option maxHeartbeats 2400000

open private plane_stokes from NonlinearBKNMorphism.Geometry.Energy.GlobalBeltramiPairing

/-- For the planar coefficient convention, Stokes' formula and
integrability for a compactly supported smooth (1,0) form. -/
theorem plane_exact (f : ℂ → ℂ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (delBar f) volume ∧ (∫ z, delBar f z) = 0 := by
  have hD : Continuous (fderiv ℝ f) := hs.continuous_fderiv (by simp)
  have h : Continuous (delBar f) :=
    continuous_const.mul ((hD.clm_apply continuous_const).add
      (continuous_const.mul (hD.clm_apply continuous_const)))
  have hc' : HasCompactSupport (delBar f) :=
    (hc.fderiv ℝ).comp_left (g := fun A : ℂ →L[ℝ] ℂ =>
      (2 : ℂ)⁻¹ * (A 1 + I * A I)) (by simp)
  exact ⟨h.integrable_of_hasCompactSupport hc',
    plane_stokes hc (fun _ hz => image_eq_zero_of_notMem_tsupport hz)
      (fun _ => hs.contDiffAt)⟩

/-- The kernel is evaluated at a - z in the Cauchy transform, giving
the minus sign when the pole is written as (z - a)⁻¹. -/
theorem plane_cauchy_residue (g : ℂ → ℂ) (hs : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (a : ℂ) : (∫ z, delBar g z * (z - a)⁻¹) = -(Real.pi : ℂ) * g a := by
  rw [← reproduce g hs hc a, transform, convolution_eq_swap, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change delBar g z * (z - a)⁻¹ =
    -(Real.pi : ℂ) * (cauchyKernel (a - z) * LocalDolbeault.dbar g z 1)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd : LocalDolbeault.dbar g z 1 = delBar g z := by
    simp only [LocalDolbeault.dbar,LocalDolbeault.antiPart_apply,smul_eq_mul,mul_one,delBar]
  rw [hd,cauchyKernel,← neg_sub z a,mul_inv_rev,inv_neg]
  calc
    _ = (Real.pi : ℂ) * (Real.pi : ℂ)⁻¹ * (delBar g z * (z - a)⁻¹) := by
      rw [mul_inv_cancel₀ hπ,one_mul]
    _ = _ := by ring

end ComplexFiberBundle.Geometry.HodgeVariation.LineCurvature
