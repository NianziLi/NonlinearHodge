import NonlinearBKNMorphism.Geometry.HodgeVariation.CauchyKernelContinuity
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

def evaluation (A : E →L[ℂ] C(K,ℂ)) (t : K) : E →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ t).comp A

/-- Precompactness from operator-norm continuity of the evaluating
functionals. -/
theorem compact_evaluation (A : E →L[ℂ] C(K,ℂ)) (hc : Continuous (evaluation A)) :
    IsCompactOperator A := by
  let U := closedBall (0 : E) 1
  let S := A '' U
  have he : Equicontinuous (fun a : S => (a.val : K → ℂ)) := by
    intro k
    apply Metric.equicontinuousAt_iff_pair.mpr
    intro ε hε
    let V := {y | dist (evaluation A y) (evaluation A k) < ε/2}
    have hv : V ∈ 𝓝 k := hc.tendsto k (ball_mem_nhds _ (half_pos hε))
    refine ⟨V,hv,?_⟩
    rintro x hx y hy ⟨_,a,ha,rfl⟩
    have h := (dist_triangle_right (evaluation A x) (evaluation A y) (evaluation A k)).trans_lt
      ((add_lt_add (show dist (evaluation A x) (evaluation A k) < ε/2 from hx)
        (show dist (evaluation A y) (evaluation A k) < ε/2 from hy)).trans_eq (add_halves ε))
    rw [dist_eq_norm]
    have hh : ‖evaluation A x - evaluation A y‖ < ε :=
      lt_of_eq_of_lt (dist_eq_norm _ _).symm h
    exact ((ContinuousLinearMap.le_opNorm (evaluation A x - evaluation A y) a).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp ha))).trans_lt hh
  have ht : T2Space (UniformOnFun K ℂ {A | IsCompact A}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr
      (fun k => mem_sUnion_of_mem (mem_singleton k) isCompact_singleton))
  apply (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image A).mpr
  refine ⟨U,closedBall_mem_nhds _ one_pos,?_⟩
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (𝔖 := {B : Set K | IsCompact B}) (F := fun u : C(K, ℂ) => (u : K → ℂ))
    (fun _ h => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun B _ => he.equicontinuousOn B) ?_
  intro B _ k _
  refine ⟨closedBall 0 ‖A‖,isCompact_closedBall _ _,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact mem_closedBall_zero_iff.mpr
    ((ContinuousMap.norm_coe_le_norm (A u) k).trans ((A.le_opNorm u).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hu))))

open KernelEstimate

theorem solver_estimate (z w : ↥Disk) (q : C(↥Disk,ℂ)) :
    ‖solver q w - solver q z‖ ≤ (∫ t, ‖kernel w t - kernel z t‖) * ‖q‖ := by
  let H := fun (x : ℂ) t => cauchyKernel (x-t) * extend q t
  have hi (x : ℂ) : Integrable (H x) volume :=
    (extend_compact q).convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ).flip
      (extend_continuous q) locallyIntegrable_cauchyKernel x
  have he (x : ↥Disk) : solver q x = ∫ t, H x t :=
    convolution_eq_swap (μ := volume) (f := cauchyKernel) (g := extend q) (x := x.val)
      (ContinuousLinearMap.mul ℝ ℂ)
  rw [he,he,← integral_sub (hi w) (hi z),← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((hi w).sub (hi z)).norm
      (((integrable_kernel w).sub (integrable_kernel z)).norm.mul_const _) ?_)
  intro t
  change ‖H w t - H z t‖ ≤ ‖kernel w t - kernel z t‖ * ‖q‖
  have h (x : ℂ) : H x t = kernel x t * q (clamp t) := by
    unfold H kernel extend
    rw [Complex.real_smul]; ring
  rw [h,h,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _)

theorem compact_solver : IsCompactOperator solver := by
  refine compact_evaluation _ (continuous_iff_continuousAt.mpr fun z => ?_)
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have hl := (translate_limit z.val).comp
    (continuous_subtype_val.tendsto z)
  filter_upwards [hl (gt_mem_nhds hε)] with w hw
  rw [dist_eq_norm]
  exact lt_of_le_of_lt
    ((evaluation solver w - evaluation solver z).opNorm_le_bound
      (show 0 ≤ ∫ t, ‖kernel w t - kernel z t‖ by positivity)
      (solver_estimate z w)) hw

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
