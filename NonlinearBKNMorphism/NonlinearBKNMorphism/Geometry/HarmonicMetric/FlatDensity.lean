import NonlinearBKNMorphism.Geometry.HarmonicMetric.FlatFubiniStudy
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Symplectic density of the product metric
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.FlatFS

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 256

theorem frame (i : Fin 2) (j : Bool) (k : Fin 2) :
    realFrame 2 (i,j) k = if k = i then (if j then I else 1) else 0 := by
  change complexify ((Pi.basisFun ℝ (Fin 2 × Bool)) (i,j)) k = _
  cases j <;> by_cases h : k = i <;> simp [complexify,Pi.basisFun_apply,h]

theorem determinant (a b : ℝ) (x : Z) :
    (formMatrix (metric a b x)).det = (a * (b / denom x ^ 2)) ^ 2 := by
  let e := (Equiv.refl (Fin 2)).prodCongr finTwoEquiv
  have h : (formMatrix (metric a b x)).submatrix e e =
      Matrix.kronecker !![a,0;0,b / denom x ^ 2] !![(0:ℝ),-1;1,0] := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [e,formMatrix,metric_apply,area_apply,frame,finTwoEquiv]
  rw [← Matrix.det_submatrix_equiv_self e,h,Matrix.kronecker,Matrix.det_kronecker,
    Matrix.det_fin_two_of,Matrix.det_fin_two_of]
  simp

theorem density {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Z) :
    symplecticDensity (metric a b x) = a * (b / denom x ^ 2) := by
  have hd := pos x
  rw [symplecticDensity,determinant,abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

theorem logarithm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logDens (metric a b) = fun x => Real.log a + Real.log b - 2 * Real.log (denom x) := by
  funext x
  have h := (pos x).ne'
  rw [logDens,density ha hb,Real.log_mul ha.ne' (by positivity),Real.log_div hb.ne'
    (pow_ne_zero _ h),Real.log_pow]
  push_cast
  ring

end NonlinearBKNMorphism.Polarized.Jumping.FlatFS

