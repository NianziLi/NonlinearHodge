import NonlinearBKNMorphism.Analysis.Bochner.ExteriorCoordinatePair
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorCofactor

/-!
# Evaluation of an alternating two-form in a paired frame

A reconstruction identity for vectors suffices to evaluate the exterior
algebra expression of an alternating bilinear form in a paired frame.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open ExteriorAlgebra HermitianTwoForm
open private sum_paired_blocks from NonlinearBKNMorphism.Analysis.Bochner.ExteriorCoordinatePair

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- Evaluation of the exterior product of two covectors as a minor. -/
theorem wedgeEval_ι_pair (v w : E) (a b : Module.Dual ℝ E) :
    wedgeEval ![v, w] (ι ℝ a * ι ℝ b) = a v * b w - a w * b v := by
  have he : ι ℝ a * ι ℝ b = ιMulti ℝ 2 ![a, b] := by
    rw [ιMulti_succ_apply, ιMulti_succ_apply, ιMulti_zero_apply, mul_one]
    rfl
  rw [he, wedgeEval_multi, Matrix.det_fin_two]
  rfl

/-- Evaluation of the paired-frame expression for an alternating bilinear form.
The paired family is only required to reconstruct every vector. -/
theorem wedgeEval_pair_form (e f : Fin n → E) (x y : Fin n → Module.Dual ℝ E)
    (h : ∀ v : E, ∑ i, (x i v • e i + y i v • f i) = v)
    (A : LinearMap.BilinForm ℝ E) (ha : A.IsAlt) (v w : E) :
    wedgeEval ![v, w] (HermitianTwoForm.form x y (fun i => A (e i) (f i))
      (fun i j => A (e i) (e j)) (fun i j => A (e i) (f j))
      (fun i j => A (f i) (e j)) (fun i j => A (f i) (f j))) = A v w := by
  let p := fun (z : E) (i : Fin n) => x i z • e i + y i z • f i
  have hs : A v w = ∑ i, ∑ j, A (p v i) (p w j) := by
    calc
      A v w = A (∑ i, p v i) (∑ j, p w j) := by
        rw [show ∑ i, p v i = v from h v, show ∑ j, p w j = w from h w]
      _ = _ := by
        simp only [map_sum, LinearMap.sum_apply]
        exact Finset.sum_comm
  rw [hs, sum_paired_blocks, form, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · simp only [U, p, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, wedgeEval_ι_pair, ha.self_eq_zero]
    rw [← ha.neg_eq (e i) (f i)]
    ring
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [off, p, map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, wedgeEval_ι_pair]
    rw [← ha.neg_eq (e i) (e j), ← ha.neg_eq (e i) (f j),
      ← ha.neg_eq (f i) (e j), ← ha.neg_eq (f i) (f j)]
    ring

end NonlinearBKNMorphism.Bochner
