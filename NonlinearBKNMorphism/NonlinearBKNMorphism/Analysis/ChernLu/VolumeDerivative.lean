import NonlinearBKNMorphism.Analysis.ChernLu.GreenFormula
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Differentiating the volume density in real coordinates

Only the diagonal terms contribute to the derivative of the determinant
at the identity. Multiplying by the inverse at the centre of the chart
reduces the general case to this one. A constant multiple of the volume
density is allowed, so the choice between ωⁿ and ωⁿ/n! is immaterial.
-/
noncomputable section
namespace NonlinearBKNMorphism.ChernLu

open Finset Equiv Filter
open scoped Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem det_identity_deriv (M : E → Matrix ι ι ℝ)
    (h : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) (hx : M x = 1) :
    HasFDerivAt (fun y => (M y).det)
      (∑ i, fderiv ℝ (fun y => M y i i) x) x := by
  let g (σ : Perm ι) (i : ι) (y : E) := M y (σ i) i
  let e (σ : Perm ι) := ((Perm.sign σ : ℤ) : ℝ)
  have hσ (σ : Perm ι) := (HasFDerivAt.finsetProd (u := univ) (g := g σ)
    (fun i _ => (h (σ i) i).hasFDerivAt)).const_smul (e σ)
  have hs := HasFDerivAt.fun_sum (u := univ) (fun σ _ => hσ σ)
  have he : (fun y => (M y).det) = (fun y => ∑ σ, e σ • ∏ i, g σ i y) := by
    funext y; simp only [Matrix.det_apply', e, g, smul_eq_mul]
  rw [he]
  apply hs.congr_fderiv
  rw [sum_eq_single (1 : Perm ι)]
  · simp [g, e, hx]
  · intro σ _ hne
    obtain ⟨j, hj⟩ := not_forall.mp (mt Equiv.ext hne)
    change σ j ≠ j at hj
    have hp (i : ι) : ∏ l ∈ univ.erase i, g σ l x = 0 := by
      by_cases hji : j = i
      · refine prod_eq_zero (mem_erase.mpr ⟨by rw [← hji]; exact hj, mem_univ (σ j)⟩) ?_
        simp [g, hx, σ.injective.ne hj]
      · exact prod_eq_zero (mem_erase.mpr ⟨hji, mem_univ j⟩) (by simp [g, hx, hj])
    simp only [hp, zero_smul, sum_const_zero, smul_zero]
  · simp

/-- The weighted inverse identity uses the sign D W = −r Id.
The only volume assumption is an equality of determinants on a
neighbourhood, allowing a fixed chartwise normalizing factor. -/
theorem volume_derivative {r : E → ℝ} {D : ι → ι → ℝ} {W : ι → ι → E → ℝ}
    (hr : 0 < r x) (h : DifferentiableAt ℝ r x)
    (hw : ∀ i j, DifferentiableAt ℝ (W i j) x)
    (hd : ∀ i j, D i j = -D j i)
    (hinv : ∀ i k, ∑ j, D i j * W j k x = if i = k then -r x else 0)
    (hdens : ∃ c : ℝ, ∀ᶠ y in 𝓝 x,
      (Matrix.of fun i j => W i j y).det = c * (r y)^2) (v : E) :
    2 * fderiv ℝ r x v = ∑ i, ∑ j, D i j * fderiv ℝ (W i j) x v := by
  let C := Matrix.of fun i j => (-r x)⁻¹ * D i j
  let M := fun y => C * Matrix.of fun i j => W i j y
  have hx : M x = 1 := by
    ext i k
    simp only [M, Matrix.mul_apply, Matrix.of_apply, C, mul_assoc, ← mul_sum, hinv]
    by_cases h1 : i = k <;> simp [Matrix.one_apply, h1, hr.ne']
  have jet (i j : ι) : HasFDerivAt (fun y => M y i j)
      (∑ l, C i l • fderiv ℝ (W l j) x) x := by
    simpa only [M, Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] using
      (HasFDerivAt.fun_sum (u := univ) (fun l _ => (hw l j).hasFDerivAt.const_smul (C i l)))
  have hh := det_identity_deriv M (fun i j => (jet i j).differentiableAt) hx
  obtain ⟨c, hc⟩ := hdens
  let m := C.det * c
  have e : (fun y => (M y).det) =ᶠ[𝓝 x] fun y => m * (r y * r y) := by
    filter_upwards [hc] with y hy
    simp only [M, m, Matrix.det_mul, hy, mul_assoc, sq]
  have hm : m * (r x * r x) = 1 := by
    simpa only [hx, Matrix.det_one] using e.self_of_nhds.symm
  have hder : HasFDerivAt (fun y => (M y).det) _ x :=
    ((h.hasFDerivAt.mul h.hasFDerivAt).const_smul m).congr_of_eventuallyEq e
  have identity := congrArg (fun (l : E →L[ℝ] ℝ) => l v) (hh.unique hder)
  have htrace : ∑ i, ∑ j, C i j * fderiv ℝ (W j i) x v =
      (r x)⁻¹ * ∑ i, ∑ j, D i j * fderiv ℝ (W i j) x v := by
    rw [sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [C, Matrix.of_apply, hd j i, inv_neg, neg_mul_neg, mul_assoc]
  simp only [(jet _ _).fderiv, _root_.sum_apply, smul_apply, smul_eq_mul,
    add_apply, htrace] at identity
  have hmx : m * r x = (r x)⁻¹ := by
    apply mul_right_cancel₀ hr.ne'
    rw [mul_assoc, hm, inv_mul_cancel₀ hr.ne']
  apply mul_left_cancel₀ (inv_ne_zero hr.ne')
  rw [identity, ← hmx]
  ring

end NonlinearBKNMorphism.ChernLu

