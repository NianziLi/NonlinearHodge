import NonlinearBKNMorphism.Geometry.Correspondence.SmoothAverages
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Existence of rotation invariant averaging kernels

Choose a Hermitian norm transported from a complex basis, then use a
smooth cutoff of its square. This works even if the given norm has
nonsmooth unit sphere.
-/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology Pointwise

namespace NonlinearBKNMorphism.ProjectiveMonodromy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [MeasurableSpace E]

namespace AveragingKernel

variable [FiniteDimensional ℂ E] [BorelSpace E]

local instance finiteRealKernel : FiniteDimensional ℝ E := Module.Finite.trans (R := ℝ) ℂ E

theorem exists_kernel (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) :
    Nonempty (AveragingKernel μ r) := by
  let n := Module.finrank ℂ E
  let H := EuclideanSpace ℂ (Fin n)
  let e : E ≃L[ℂ] H := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv _ _).symm
  have hu : e.symm ⁻¹' ball 0 (r / 4) ∈ 𝓝 (0 : H) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact ball_mem_nhds _ (by positivity))
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hu
  let ψ (w : E) := expNegInvGlue (δ ^ 2 - ‖e w‖ ^ 2)
  have hψ : ContDiff ℝ ∞ ψ := by
    have he : ContDiff ℝ ∞ e := (e.toContinuousLinearMap.restrictScalars ℝ).contDiff
    exact expNegInvGlue.contDiff.comp (contDiff_const.sub (he.norm_sq ℂ))
  have hψ₀ : 0 < ψ 0 := by
    apply expNegInvGlue.pos_of_pos
    simp [sq_pos_of_pos hδ]
  have hψn (w : E) : 0 ≤ ψ w := expNegInvGlue.nonneg _
  have supp : tsupport ψ ⊆ closedBall 0 (r / 4) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro w hw
    have he : ‖e w‖ < δ := by
      by_contra! h
      exact hw (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hδ.le h 2)))
    have hw' := hs (mem_ball_zero_iff.mpr he)
    apply ball_subset_closedBall
    simpa using hw'
  have hc : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp
  have hm : 0 < ∫ w, ψ w ∂μ := by
    refine (integral_pos_iff_support_of_nonneg hψn
      (hψ.continuous.integrable_of_hasCompactSupport hc)).mpr ?_
    exact hψ.continuous.isOpen_support.measure_pos μ ⟨0,hψ₀.ne'⟩
  let m := ∫ w, ψ w ∂μ
  refine ⟨⟨fun w => m⁻¹ * ψ w,contDiff_const.mul hψ,
    fun w => mul_nonneg (inv_nonneg.mpr hm.le) (hψn w),?_,?_,?_⟩⟩
  · refine Subset.trans ?_ (supp.trans (closedBall_subset_ball (by linarith : r / 4 < r / 2)))
    apply closure_mono
    intro w hw
    exact fun h => hw (by simp [h])
  · intro u hu w
    simp only [ψ,map_smul,norm_smul,hu,one_mul]
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'

end AveragingKernel

end NonlinearBKNMorphism.ProjectiveMonodromy
