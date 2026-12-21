import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Tactic.Linarith

open Metric Set

namespace ComplexFiberBundle.Geometry.Mabuchi

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Set E} {f : E → F}
  {a : E} {ρ M : ℝ}

/-- Apply the one-variable Cauchy estimate on the disk in each unit direction. -/
theorem holomorphicInteriorFirstBound (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hB : closedBall a ρ ⊆ U) (hbound : ∀ x ∈ closedBall a ρ, ‖f x‖ ≤ M) :
    ‖fderiv ℂ f a‖ ≤ M / ρ := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hM hρ.le) ?_
  intro v hv
  let L : ℂ → E := fun z ↦ a + z • v
  have hL (z : ℂ) : HasDerivAt L v z := by
    simpa [L] using ((hasDerivAt_id' z).smul_const v).const_add a
  have hmap : MapsTo L (closedBall 0 ρ) (closedBall a ρ) := by
    intro z hz
    simpa [L, mem_closedBall, dist_eq_norm_sub, norm_smul, hv] using hz
  have hd : DifferentiableOn ℂ (f ∘ L) (closedBall (0 : ℂ) ρ) :=
    hf.comp (fun z _ ↦ (hL z).differentiableAt.differentiableWithinAt)
      (fun _ hx ↦ hB (hmap hx))
  have hcomp := (hf.differentiableAt (hU.mem_nhds
    (hB (hmap (mem_closedBall_self hρ.le))))).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hL 0)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
    (hd.diffContOnCl_ball (Subset.refl _)) (fun z hz ↦ hbound _ (hmap (sphere_subset_closedBall hz)))
  rw [hcomp.deriv] at hc
  simpa [L] using hc

/-- At each step spend a radius h, keeping a uniform bound on the smaller closed ball. -/
theorem holomorphicInteriorComplexStep [CompleteSpace F] (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hM : 0 ≤ M) (hB : closedBall a ρ ⊆ U)
    (hbound : ∀ x ∈ closedBall a ρ, ‖f x‖ ≤ M) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    ∀ x ∈ closedBall a (ρ - k * h), ‖iteratedFDeriv ℂ k f x‖ ≤ M * h⁻¹ ^ k := by
  induction k with
  | zero => simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_mul, sub_zero,
      pow_zero, mul_one] using hbound
  | succ k ih =>
    intro x hx
    have hins : closedBall x h ⊆ closedBall a (ρ - k * h) := by
      refine closedBall_subset_closedBall' ?_
      rw [mem_closedBall, Nat.cast_succ] at hx
      linarith
    have hu : closedBall x h ⊆ U :=
      hins.trans ((closedBall_subset_closedBall (sub_le_self _ (mul_nonneg
        (Nat.cast_nonneg k) hh.le))).trans hB)
    rw [← norm_fderiv_iteratedFDeriv, pow_succ, ← mul_assoc, ← div_eq_mul_inv]
    exact holomorphicInteriorFirstBound hU (hf.iteratedFDeriv k).differentiableOn hh
      (mul_nonneg hM (pow_nonneg (inv_nonneg.mpr hh.le) k)) hu (fun y hy ↦ ih y (hins hy))

/-- For a holomorphic map on an open set, the m-th real Fréchet derivative is bounded
by the complex Cauchy estimate. Real scalar structures are induced from ℂ. -/
theorem holomorphicInteriorRealDerivativeBound [FiniteDimensional ℂ F]
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hB : closedBall a ρ ⊆ U) (hbound : ∀ x ∈ closedBall a ρ, ‖f x‖ ≤ M)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖iteratedFDeriv ℝ m f a‖ ≤ M * ((m : ℝ) / ρ) ^ m := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hstep := holomorphicInteriorComplexStep hU hf hM hB hbound (div_pos hρ hm') m a
    (mem_closedBall_self (by rw [mul_div_cancel₀ _ hm'.ne', sub_self]))
  have hca : ContDiffAt ℂ m f a :=
    (hf a (hB (mem_closedBall_self hρ.le))).contDiffAt
  rw [← hca.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars]
  rwa [inv_div] at hstep

end ComplexFiberBundle.Geometry.Mabuchi
