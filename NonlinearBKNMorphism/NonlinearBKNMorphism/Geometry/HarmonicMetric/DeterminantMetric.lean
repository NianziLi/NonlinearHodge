import NonlinearBKNMorphism.Geometry.Graphs.Unitary
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

/-!
# Determinant metric in a fixed complex frame

The Hermitian forms are linear in the second variable. In frame
coordinates the transition matrix thus acts by conjugate transpose
on the left and by the original matrix on the right.
-/

noncomputable section
namespace NonlinearBKNMorphism.HarmonicMetric.DetMetric

open scoped Matrix ComplexConjugate ComplexOrder ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Graphs.Hermitian E ((ContinuousLinearMap.lsmul ℝ ℂ (E := E) Complex.I).toLinearMap)

private abbrev Idx (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Fin (Module.finrank ℂ E)

private def basis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Module.Basis (Idx E) ℂ E := Module.finBasis ℂ E

private def gram (h : E → E → ℂ) : Matrix (Idx E) (Idx E) ℂ :=
  Matrix.of (fun i j => h (basis E i) (basis E j))

def weight (h : E → E → ℂ) : ℝ := (gram h).det.re

variable (H K : Form E)

omit [FiniteDimensional ℂ E] in
private theorem cLinear (a b : E) (z : ℂ) :
    H.form a (z • b) = z * H.form a b := by
  have hs : z • b = z.re • b + z.im • (Complex.I • b) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  have hi : H.form a (Complex.I • b) = Complex.I * H.form a b := H.linear_I _ _
  rw [hs, map_add, map_smul, map_smul, hi, Complex.real_smul, Complex.real_smul]
  rw [← mul_assoc, ← add_mul, Complex.re_add_im]

omit [FiniteDimensional ℂ E] in
private theorem cAnti (a b : E) (z : ℂ) :
    H.form (z • a) b = conj z * H.form a b := by
  rw [H.symm, cLinear, star_mul, ← H.symm a b, mul_comm]
  rfl

private theorem gram_eval (x y : Idx E → ℂ) :
    H.form ((basis E).equivFun.symm x) ((basis E).equivFun.symm y) =
      star x ⬝ᵥ (gram (fun a b => H.form a b) *ᵥ y) := by
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
  simp only [LinearMap.sum_apply, cAnti, map_sum, cLinear, Matrix.mulVec, dotProduct,
    gram, Matrix.of_apply, Pi.star_apply, starRingEnd_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [FiniteDimensional ℂ E] in
private theorem diagonal_pos (x : E) (hx : x ≠ 0) : 0 < H.form x x := by
  have hi := congrArg Complex.im (H.symm x x)
  change (H.form x x).im = -(H.form x x).im at hi
  exact Complex.pos_iff.mpr ⟨H.pos x hx, by linarith⟩

theorem weight_pos : 0 < weight (fun v w => H.form v w) := by
  have hp : (gram (fun v w => H.form v w)).PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    constructor
    · exact Matrix.ext fun i j => (H.symm _ _).symm
    · intro x hx
      rw [← gram_eval H]
      exact diagonal_pos H _ ((map_ne_zero_iff _ (basis E).equivFun.symm.injective).mpr hx)
  exact (Complex.pos_iff.mp hp.det_pos).1

private theorem gram_change (L : E ≃ₗ[ℂ] E)
    (h : ∀ a b, K.form a b = H.form (L a) (L b)) :
    gram (fun v w => K.form v w) =
      (LinearMap.toMatrix (basis E) (basis E) L.toLinearMap)ᴴ *
      (gram (fun v w => H.form v w) *
        LinearMap.toMatrix (basis E) (basis E) L.toLinearMap) := by
  apply Matrix.ext
  intro i j
  have he := gram_eval H ((basis E).equivFun (L (basis E i)))
    ((basis E).equivFun (L (basis E j)))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at he
  rw [gram, Matrix.of_apply, h, he]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
    LinearEquiv.coe_coe, Matrix.mulVec, dotProduct, Pi.star_apply, Module.Basis.equivFun_apply]

theorem weight_change (L : E ≃ₗ[ℂ] E)
    (h : ∀ a b, K.form a b = H.form (L a) (L b)) :
    weight (fun v w => K.form v w) =
      weight (fun v w => H.form v w) * ‖LinearMap.det L.toLinearMap‖ ^ 2 := by
  unfold weight
  rw [gram_change H K L h, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
    LinearMap.det_toMatrix, mul_left_comm, mul_comm (star _), ← starRingEnd_apply,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem weight_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : V → E → E → ℂ} {x : V}
    (hh : ∀ a b, ContDiffAt ℝ ∞ (fun y => h y a b) x) :
    ContDiffAt ℝ ∞ (fun y => weight (h y)) x := by
  have hf : ContDiffAt ℝ ∞ (fun y => (gram (h y)).det) x := by
    simp only [Matrix.det_apply', gram, Matrix.of_apply]
    fun_prop
  exact Complex.reCLM.contDiff.contDiffAt.comp x hf

end NonlinearBKNMorphism.HarmonicMetric.DetMetric
