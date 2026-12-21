import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open scoped ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

/-- The real Euclidean heat kernel with diffusion coefficient one. -/
def kernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (t : ℝ) (x : E) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ ^ Module.finrank ℝ E * Real.exp (-‖x‖ ^ 2 / (4*t))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem kernel_smooth {t : ℝ} (ht : 0 < t) (x : E) :
    ContDiffAt ℝ ∞ (fun p : E × ℝ => kernel p.2 p.1) (x,t) := by
  have hp : 0 < 4 * Real.pi * t := by positivity
  have hf : ContDiffAt ℝ ∞ (fun p : E × ℝ => 4 * Real.pi * p.2) (x,t) :=
    contDiffAt_const.mul contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (fun p : E × ℝ => 4 * p.2) (x,t) :=
    contDiffAt_const.mul contDiffAt_snd
  exact (((hf.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').pow (Module.finrank ℝ E)).mul
    (((contDiffAt_fst.norm_sq ℝ).neg.div hd (show 4*t ≠ 0 by positivity)).exp)

private lemma kernel_space_diff {t : ℝ} (ht : 0 < t) (x : E) :
    DifferentiableAt ℝ (kernel t) x :=
  ((kernel_smooth ht x).comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
    (by simp)

theorem kernel_deriv {t : ℝ} (ht : 0 < t) (x v : E) :
    fderiv ℝ (kernel t) x v = -(inner ℝ x v / (2*t)) * kernel t x := by
  let c := (Real.sqrt (4 * Real.pi * t))⁻¹ ^ Module.finrank ℝ E
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.neg.mul_const (4*t)⁻¹).exp.const_mul c)
  have he : kernel t = fun y : E => c * Real.exp ((-‖y‖ ^ 2) * (4*t)⁻¹) := by
    funext y
    simp only [kernel, c, div_eq_mul_inv]
  simp only [Pi.neg_apply, id_eq] at hd
  rw [he, hd.fderiv]
  simp only [smul_apply, neg_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul, two_smul]
  field_simp
  ring

theorem kernel_hessian {t : ℝ} (ht : 0 < t) (x v w : E) :
    fderiv ℝ (fderiv ℝ (kernel t)) x v w =
      (inner ℝ x v * inner ℝ x w / (4*t^2) - inner ℝ v w / (2*t)) * kernel t x := by
  let L : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let c := -(2*t)⁻¹
  have he : fderiv ℝ (kernel (E := E) t) = (fun y : E => kernel t y * c) • (L : E → (E →L[ℝ] ℝ)) := by
    funext y
    ext u
    rw [kernel_deriv ht]
    change _ = kernel t y * c * inner ℝ y u
    simp only [c, div_eq_mul_inv]
    ring
  have hd := kernel_space_diff ht x
  rw [he, fderiv_smul (hd.mul_const c) L.differentiableAt, L.fderiv,
    fderiv_mul_const hd]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, kernel_deriv ht]
  change kernel t x * c * inner ℝ v w +
    c * (-(inner ℝ x v / (2*t)) * kernel t x) * inner ℝ x w = _
  unfold c
  field_simp
  ring

private lemma prefactor_deriv {t : ℝ} (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun s => (Real.sqrt (4 * Real.pi * s))⁻¹ ^ n)
      (-((n : ℝ) / (2*t)) * (Real.sqrt (4 * Real.pi * t))⁻¹ ^ n) t := by
  have hp : 0 < 4 * Real.pi * t := by positivity
  have hq := Real.sqrt_pos.mpr hp
  have hd : HasDerivAt (fun s => (Real.sqrt (4 * Real.pi * s))⁻¹)
      (-(1 / (2*t)) * (Real.sqrt (4 * Real.pi * t))⁻¹) t := by
    convert ((((hasDerivAt_id' t).const_mul (4 * Real.pi)).sqrt hp.ne').inv hq.ne') using 1
    rw [Real.sq_sqrt hp.le]
    field_simp
  convert hd.pow n using 1
  cases n with
  | zero => simp
  | succ m =>
    rw [pow_succ]
    simp only [Nat.add_sub_cancel]
    ring

private lemma kernel_time {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun s => kernel s x)
      ((‖x‖^2 / (4*t^2) - (Module.finrank ℝ E : ℝ) / (2*t)) * kernel t x) t := by
  have hd : HasDerivAt (fun s => -‖x‖ ^ 2 / (4*s)) (‖x‖^2 / (4*t^2)) t := by
    convert (hasDerivAt_const t (-‖x‖ ^ 2)).div ((hasDerivAt_id' t).const_mul 4)
      (show 4*t ≠ 0 by positivity) using 1
    field_simp
    ring
  convert (prefactor_deriv ht (Module.finrank ℝ E)).mul hd.exp using 1
  · rfl
  unfold kernel
  ring

/-- The Euclidean heat equation with the Laplacian taken in any
orthonormal basis, including the empty basis in dimension zero. -/
theorem kernel_heat {t : ℝ} (ht : 0 < t) (x : E) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) :
    HasDerivAt (fun s => kernel s x)
      (∑ i, fderiv ℝ (fderiv ℝ (kernel t)) x (e i) (e i)) t := by
  have h₁ (i : ι) : inner ℝ (e i) (e i) = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
  have h₂ : (∑ i, inner ℝ x (e i) * inner ℝ x (e i)) = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← e.sum_inner_mul_inner x x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm x (e i)]
  convert kernel_time ht x using 1
  simp only [kernel_hessian ht, h₁, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.sum_div, h₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Module.finrank_eq_card_basis e.toBasis]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
