import NonlinearBKNMorphism.Examples.Subfibrations.HiggsMetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Wirtinger derivatives in a holomorphic frame

The metric is assumed smooth entrywise. The same regularity of the
inverse matrix and of the Chern coefficient is a consequence.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Comparison

open Filter Matrix Complex
open scoped Matrix Topology ComplexConjugate ContDiff

variable {H K : ℂ → M} {z : ℂ}

def Smooth (H : ℂ → M) (z : ℂ) : Prop :=
  ∀ i j, ContDiffAt ℝ ∞ (fun w => H w i j) z

theorem Smooth.mul (h : Smooth H z) (k : Smooth K z) :
    Smooth (fun w => H w * K w) z := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((h i 0).mul (k 0 j)).add ((h i 1).mul (k 1 j))

theorem Smooth.sub (h : Smooth H z) (k : Smooth K z) :
    Smooth (fun w => H w - K w) z := fun i j => (h i j).sub (k i j)

theorem Smooth.inv (h : Smooth H z) (hu : IsUnit (H z)) :
    Smooth (fun w => (H w)⁻¹) z := by
  have h₁ : ContDiffAt ℝ ∞ (fun w => (H w).det) z := by
    simp only [Matrix.det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have h₂ : ContDiffAt ℝ ∞ (fun w => (H w).det⁻¹) z :=
    h₁.inv ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  apply h₂.mul
  simp only [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  · exact h 0 0

theorem Smooth.trace (h : Smooth H z) : ContDiffAt ℝ ∞ (fun w => (H w).trace) z := by
  simp only [Matrix.trace, Fin.sum_univ_two, diag_apply]
  exact (h 0 0).add (h 1 1)

theorem Smooth.diff (h : Smooth H z) (t : ℂ) : Smooth (dM t H) z := by
  intro i j
  have hs := (h i j).fderiv_right (m := ∞) (by simp)
  exact ((hs.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (hs.clm_apply contDiffAt_const))).div_const _

theorem Smooth.congr (h : Smooth H z) (e : K =ᶠ[𝓝 z] H) : Smooth K z :=
  fun i j => (h i j).congr_of_eventuallyEq (e.mono fun _ hw => congrFun (congrFun hw i) j)

theorem dM_congr (e : H =ᶠ[𝓝 z] K) (t : ℂ) : dM t H z = dM t K z := by
  ext i j
  have e' : (fun w => H w i j) =ᶠ[𝓝 z] fun w => K w i j := e.mono fun _ hi => congrFun (congrFun hi i) j
  simp only [dM,diff,e'.fderiv_eq]

variable {f g : ℂ → ℂ} (t : ℂ)

theorem diff_add (h : ContDiffAt ℝ ∞ f z) (k : ContDiffAt ℝ ∞ g z) :
    diff t (fun w => f w + g w) z = diff t f z + diff t g z := by
  simp only [diff,fderiv_fun_add (h.differentiableAt (by simp)) (k.differentiableAt (by simp)),
    _root_.add_apply]
  ring

theorem diff_mul (h : ContDiffAt ℝ ∞ f z) (k : ContDiffAt ℝ ∞ g z) :
    diff t (fun w => f w * g w) z = diff t f z * g z + f z * diff t g z := by
  simp only [diff,fderiv_fun_mul (h.differentiableAt (by simp)) (k.differentiableAt (by simp)),
    _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem dM_sub (h : Smooth H z) (k : Smooth K z) :
    dM t (fun w => H w - K w) z = dM t H z - dM t K z := by
  ext i j
  simp only [dM,diff, Matrix.sub_apply, fderiv_fun_sub ((h i j).differentiableAt (by simp))
    ((k i j).differentiableAt (by simp)),_root_.sub_apply]
  ring

theorem dM_mul (h : Smooth H z) (k : Smooth K z) :
    dM t (fun w => H w * K w) z = dM t H z * K z + H z * dM t K z := by
  ext i j
  simp only [dM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
  rw [diff_add t ((h i 0).mul (k 0 j)) ((h i 1).mul (k 1 j)),
    diff_mul t (h i 0) (k 0 j), diff_mul t (h i 1) (k 1 j)]
  ring

theorem diff_trace (h : Smooth H z) :
    diff t (fun w => (H w).trace) z = (dM t H z).trace := by
  simp only [Matrix.trace, Fin.sum_univ_two, diag_apply, dM]
  exact diff_add t (h 0 0) (h 1 1)

theorem dM_hermitian (h : Smooth H z) (hh : ∀ᶠ w in 𝓝 z, (H w)ᴴ = H w) :
    dM I H z = (dM (-I) H z)ᴴ := by
  have e : H =ᶠ[𝓝 z] fun w => (H w)ᴴ := hh.mono fun w hw => hw.symm
  rw [dM_congr e]
  ext i j
  let f := fun w => H w j i
  have he : fderiv ℝ (fun w => conj (f w)) z =
      conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) := by
    exact (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      ((h j i).differentiableAt (by simp)).hasFDerivAt).fderiv
  change diff I (fun w => conj (f w)) z = conj (diff (-I) f z)
  simp [diff,he,show conj (2 : ℂ) = 2 by rw [show (2 : ℂ) = 1+1 by norm_num, map_add, map_one]]

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle.Comparison
