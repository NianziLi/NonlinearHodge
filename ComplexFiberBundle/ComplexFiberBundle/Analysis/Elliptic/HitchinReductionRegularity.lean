import ComplexFiberBundle.Analysis.Elliptic.HitchinReductionImplicit
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Lifting the weak metric inverse to stronger norms -/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section Regularity

variable {N F WeakN WeakF : Type*}
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup WeakN] [NormedSpace ℝ WeakN]
  [NormedAddCommGroup WeakF] [NormedSpace ℝ WeakF]

/-- A weak inverse gives a Banach-space inverse in stronger norms if
the operators agree under the inclusions and weak solutions gain
the regularity of the strong domain. -/
theorem exists_strongMetricEquiv_of_weak_inverse
    (M : N →L[ℝ] F) (weakEquiv : WeakN ≃L[ℝ] WeakF)
    (includeDomain : N →L[ℝ] WeakN) (includeTarget : F →L[ℝ] WeakF)
    (domain_injective : Function.Injective includeDomain)
    (target_injective : Function.Injective includeTarget)
    (compatible : ∀ v, weakEquiv (includeDomain v) = includeTarget (M v))
    (regular : ∀ v f, weakEquiv v = includeTarget f → ∃ z, includeDomain z = v) :
    ∃ B : N ≃L[ℝ] F, B.toContinuousLinearMap = M := by
  have injective : Function.Injective M := fun u v h =>
    domain_injective (weakEquiv.injective ((compatible u).trans ((congrArg includeTarget h).trans
      (compatible v).symm)))
  have surjective : Function.Surjective M := by
    intro f
    obtain ⟨z,hz⟩ := regular (weakEquiv.symm (includeTarget f)) f (weakEquiv.apply_symm_apply _)
    refine ⟨z,target_injective ?_⟩
    rw [← compatible,hz,weakEquiv.apply_symm_apply]
  refine ⟨ContinuousLinearEquiv.ofBijective M ?_ ?_, rfl⟩
  · exact LinearMap.ker_eq_bot.mpr injective
  · exact LinearMap.range_eq_top.mpr surjective

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- The implicit metric correction can be solved in the stronger
coordinate topology once weak solutions satisfy elliptic regularity. -/
theorem exists_implicit_strong_parameter_graph
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (residual : P × N → F) (atZero : residual (0,0) = 0)
    (smooth : ContDiffAt ℝ n residual (0,0))
    (A : P →L[ℝ] F) (M : N →L[ℝ] F)
    (derivative : HasFDerivAt residual (A.coprod M) (0,0))
    (weakEquiv : WeakN ≃L[ℝ] WeakF)
    (includeDomain : N →L[ℝ] WeakN) (includeTarget : F →L[ℝ] WeakF)
    (domain_injective : Function.Injective includeDomain)
    (target_injective : Function.Injective includeTarget)
    (compatible : ∀ v, weakEquiv (includeDomain v) = includeTarget (M v))
    (regular : ∀ v f, weakEquiv v = includeTarget f → ∃ z, includeDomain z = v) :
    ∃ (B : N ≃L[ℝ] F) (correction : P → N), B.toContinuousLinearMap = M ∧ correction 0 = 0 ∧
      ContDiffAt ℝ n correction 0 ∧
      HasFDerivAt correction (-(B.symm.toContinuousLinearMap.comp A)) 0 ∧
      (∀ᶠ u in 𝓝 (0 : P), residual (u,correction u) = 0) := by
  obtain ⟨B,hB⟩ := exists_strongMetricEquiv_of_weak_inverse M weakEquiv includeDomain
    includeTarget domain_injective target_injective compatible regular
  have h : HasFDerivAt residual (A.coprod B.toContinuousLinearMap) (0,0) := by
    rw [hB]
    exact derivative
  obtain ⟨correction,hc,hs,hd,solved⟩ :=
    exists_implicit_parameter_graph hn residual atZero smooth A B h
  exact ⟨B,correction,hB,hc,hs,hd,solved⟩

end Regularity

end NonlinearHodge.PaperGeometry.HitchinSlice
