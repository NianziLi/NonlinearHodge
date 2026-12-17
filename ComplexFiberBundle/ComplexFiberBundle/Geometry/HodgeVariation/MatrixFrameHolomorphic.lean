import ComplexFiberBundle.Geometry.HodgeVariation.FlatHolomorphicFrame

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Geometry.HarmonicMetrics
open NonlinearHodge.PaperGeometry.LocalDolbeault
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Frobenius

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}
local instance thetaTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance thetaModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance thetaCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule
local instance thetaCharts : ChartedSpace (HMat n) (HMat n) := chartedSpaceSelf _


theorem matrix_dbar_mul {f g : ℂ → HMat n} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w * g w) z 1 = f z * dbar g z 1 + dbar f z 1 * g z := by
  unfold dbar
  rw [fderiv_fun_mul' hf hg]
  have eval (w : ℂ) : (f z • fderiv ℝ g z + MulOpposite.op (g z) • fderiv ℝ f z) w =
      f z * fderiv ℝ g z w + fderiv ℝ f z w * g z := rfl
  rw [antiPart_apply,eval,eval,antiPart_apply,antiPart_apply]
  simp only [smul_add,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
  abel

/-- The conjugated coefficient is holomorphic to first order if the
matrix frame and field satisfy the two first-order equations. -/
theorem matrix_frame_holomorphic {T V W : ℂ → HMat n} {z : ℂ} {B : HMat n}
    (hT : DifferentiableAt ℝ T z) (hV : DifferentiableAt ℝ V z)
    (hW : DifferentiableAt ℝ W z)
    (hv : V z = 1) (hw : W z = 1) (hi : ∀ w, V w * W w = 1)
    (hb : dbar W z 1 = -B) (ht : dbar T z 1 + (B * T z - T z * B) = 0) :
    DifferentiableAt ℂ (fun w => V w * T w * W w) z := by
  have hd : dbar V z 1 = B := by
    have e := matrix_dbar_mul hV hW
    rw [funext hi,hv,hw,hb,one_mul,mul_one,
      dbar_eq_zero_of_differentiableAt (differentiableAt_const _),
      zero_apply] at e
    exact neg_add_eq_zero.mp e.symm |>.symm
  let U := fun w => V w * T w * W w
  have eq : dbar U z 1 = 0 := by
    unfold U
    rw [matrix_dbar_mul (f := fun w => V w * T w) (hV.mul hT) hW,matrix_dbar_mul hV hT,hv,hw,hb,hd,
      mul_neg,one_mul,one_mul,mul_one]
    rw [← ht]
    abel
  apply differentiableAt_of_dbar_eq_zero ((hV.mul hT).mul hW)
  ext1 v
  have h := antiPart_smul (fderiv ℝ U z) v 1
  rw [smul_eq_mul,mul_one,show antiPart (fderiv ℝ U z) 1 = 0 from eq,smul_zero] at h
  exact h

end ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal
end
