import Mathlib

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.ComplexAnalysis
namespace RegularInjection

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- Coordinates straightening a single scalar submersion, with
identity linear part. -/
theorem straighten {q : E → ℂ} {x : E} (ha : AnalyticAt ℂ q x)
    {L : E →L[ℂ] ℂ} (hd : HasFDerivAt q L x) (u : E) (hu : L u = 1) :
    ∃ s : E → E, AnalyticAt ℂ s 0 ∧ s 0 = x ∧
      HasFDerivAt s (ContinuousLinearMap.id ℂ E) 0 ∧
      (∃ V ∈ 𝓝 (0 : E), InjOn s V) ∧
      ∀ᶠ y in 𝓝 (0 : E), q (s y) - q x = L y := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let t := fun y => y - x
  let A := fun y => t y + (q y - q x - L (t y)) • u
  have hA : A x = 0 := by simp [A,t]
  have ht : AnalyticAt ℂ t x := analyticAt_id.sub analyticAt_const
  have h : AnalyticAt ℂ A x :=
    ht.add (((ha.sub analyticAt_const).sub ((L.analyticAt _).comp ht)).smul analyticAt_const)
  have dt : HasFDerivAt t (ContinuousLinearMap.id ℂ E) x :=
    (hasFDerivAt_id _).sub_const x
  have dA : HasFDerivAt A (ContinuousLinearMap.id ℂ E) x := by
    have d := dt.fun_add (((hd.sub_const (q x)).fun_sub (L.hasFDerivAt.comp x dt)).smul_const u)
    simp only [ContinuousLinearMap.comp_id,sub_self,ContinuousLinearMap.zero_smulRight,
      add_zero] at d
    exact d
  let i := ContinuousLinearEquiv.refl ℂ E
  have d : HasStrictFDerivAt A i.toContinuousLinearMap x := by
    have d := h.hasStrictFDerivAt
    rw [dA.fderiv] at d
    exact d
  let e := d.toOpenPartialHomeomorph A
  have hm : x ∈ e.source := d.mem_toOpenPartialHomeomorph_source
  have hs : AnalyticAt ℂ (⇑e.symm) (A x) := by
    obtain ⟨p,hp⟩ := h
    apply (e.hasFPowerSeriesAt_symm hm (p := p) hp (i := i) ?_).analyticAt
    apply (continuousMultilinearCurryFin1 ℂ E E).injective
    exact (hp.hasFDerivAt.unique dA).trans ((continuousMultilinearCurryFin1 ℂ E E).apply_symm_apply i.toContinuousLinearMap).symm
  refine ⟨e.symm,?_,?_,?_,?_,?_⟩
  · rwa [← hA]
  · rw [← hA]; exact e.left_inv hm
  · rw [← hA]; exact d.to_localInverse.hasFDerivAt
  · refine ⟨e.target,e.open_target.mem_nhds ?_,e.symm.injOn⟩
    rw [← hA]; exact e.map_source hm
  · rw [← hA]
    filter_upwards [d.eventually_right_inverse] with y hy
    change A (e.symm y) = y at hy
    have he := congrArg L hy
    simp only [A,map_add,map_smul,hu,smul_eq_mul,mul_one] at he
    exact (show q (e.symm y) - q x = L (t (e.symm y)) +
      (q (e.symm y) - q x - L (t (e.symm y))) by abel).trans he

theorem dimension_kernel {L : E →L[ℂ] ℂ} (h : L ≠ 0) :
    1 + Module.finrank ℂ (LinearMap.ker L.toLinearMap) = Module.finrank ℂ E := by
  have hL : Function.Surjective L.toLinearMap :=
    LinearMap.surjective_iff_ne_zero.mpr (fun e => h (by ext x; exact DFunLike.congr_fun e x))
  have e := L.toLinearMap.finrank_range_add_finrank_ker
  rw [show LinearMap.range L.toLinearMap = ⊤ from LinearMap.range_eq_top.mpr hL,
    finrank_top,Module.finrank_self] at e
  exact e

end RegularInjection
end ComplexFiberBundle.Analysis.ComplexAnalysis
end
