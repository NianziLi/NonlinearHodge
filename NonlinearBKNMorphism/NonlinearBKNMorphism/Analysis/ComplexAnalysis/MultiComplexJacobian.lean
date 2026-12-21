import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexRegularity
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexHessian

/-! # Holomorphic Jacobians and higher complex derivatives on open sets -/

noncomputable section
open Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.MultiComplexRegularity

universe u v
variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F]

/-- The Jacobian of a holomorphic map is holomorphic in a neighborhood of
every point where the map is complex differentiable on a neighborhood. -/
theorem differentiableAt_jacobian {f : E → F} {x : E}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) : DifferentiableAt ℂ (fderiv ℂ f) x :=
  differentiableAt_jacobian_of_real_smooth h (contDiffAt_of_eventually_differentiableAt h)

theorem differentiableOn_jacobian {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (fderiv ℂ f) U := by
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_jacobian
  filter_upwards [hU.mem_nhds hx] with y hy
  exact hf.differentiableAt (hU.mem_nhds hy)

private theorem smoothOrder (n : ℕ) {G : Type max u v} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] [CompleteSpace G]
    {f : E → G} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ n f U := by
  induction n generalizing G with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hf, by simp, ih (differentiableOn_jacobian hU hf)⟩

/-- Complex differentiability on an open set in finite dimension implies
continuous complex differentiability of every order. -/
theorem differentiableOn_contDiffOn_complex {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n
  cases n with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ n =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hf, by simp, smoothOrder n hU (differentiableOn_jacobian hU hf)⟩

end NonlinearHodge.PaperGeometry.MultiComplexRegularity
