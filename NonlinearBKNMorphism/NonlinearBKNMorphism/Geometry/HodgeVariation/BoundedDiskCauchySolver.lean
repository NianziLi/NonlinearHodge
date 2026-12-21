import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CauchyReproducing
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
set_option maxHeartbeats 2400000

local notation "L" => ContinuousLinearMap.mul ℝ ℂ

def clamp (z : ℂ) : ↥Disk :=
  ⟨(max 1 ‖z‖)⁻¹ • z,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg
      (by positivity : 0 ≤ (max 1 ‖z‖)⁻¹),inv_mul_le_iff₀ (by positivity),mul_one]
    exact le_max_right _ _⟩

theorem clamp_coe (z : ↥Disk) : clamp z.val = z := by
  apply Subtype.ext
  change (max 1 ‖z.val‖)⁻¹ • z.val = _
  rw [max_eq_left (mem_closedBall_zero_iff.mp z.property),inv_one,one_smul]

theorem continuous_clamp : Continuous clamp :=
  Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀
    (fun z => (by positivity : 0 < max 1 ‖z‖).ne')).smul continuous_id) _

def cut : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩

def extend (q : C(↥Disk,ℂ)) (z : ℂ) := cut z • q (clamp z)

theorem extend_coe (q : C(↥Disk,ℂ)) (z : ↥Disk) : extend q z.val = q z := by
  unfold extend
  rw [clamp_coe,cut.one_of_mem_closedBall z.property,one_smul]

theorem extend_continuous (q : C(↥Disk,ℂ)) : Continuous (extend q) :=
  cut.continuous.smul (q.continuous.comp continuous_clamp)

theorem extend_compact (q : C(↥Disk,ℂ)) : HasCompactSupport (extend q) :=
  cut.hasCompactSupport.smul_right

theorem extend_bound (q : C(↥Disk,ℂ)) (z : ℂ) : ‖extend q z‖ ≤ ‖q‖ := by
  rw [extend,norm_smul,Real.norm_of_nonneg cut.nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) cut.le_one).trans
    (ContinuousMap.norm_coe_le_norm _ _)

theorem int_extend (q : C(↥Disk,ℂ)) (z : ℂ) :
    Integrable (fun t => cauchyKernel t * extend q (z-t)) volume :=
  (extend_compact q).convolutionExists_right L locallyIntegrable_cauchyKernel
    (extend_continuous q) z

def sol (q : C(↥Disk,ℂ)) : C(↥Disk,ℂ) :=
  ⟨fun z => transform cauchyKernel (extend q) z.val,
    ((extend_compact q).continuous_convolution_right L locallyIntegrable_cauchyKernel
      (extend_continuous q)).comp continuous_subtype_val⟩

theorem sol_bound (q : C(↥Disk,ℂ)) :
    ‖sol q‖ ≤ (∫ t in ball (0:ℂ) 3, ‖cauchyKernel t‖) * ‖q‖ := by
  let B := ball (0:ℂ) 3
  let k := fun t => ‖cauchyKernel t‖
  have hB : MeasurableSet B := measurableSet_ball
  have hk : Integrable (B.indicator k) volume :=
    (integrable_indicator_iff hB).mpr (integrableOn_ball_cauchyKernel 3).norm
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖∫ t, cauchyKernel t * extend q (z.val-t)‖ ≤ _
  rw [← integral_indicator hB,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (int_extend q z.val).norm (hk.mul_const _) ?_)
  intro t
  change ‖cauchyKernel t * extend q (z.val-t)‖ ≤ B.indicator k t * ‖q‖
  rw [norm_mul]
  by_cases ht : t ∈ B
  · rw [Set.indicator_of_mem ht]
    exact mul_le_mul_of_nonneg_left (extend_bound q _) (norm_nonneg _)
  have hu : cut.rOut ≤ dist (z.val-t) 0 := by
    change 2 ≤ dist (z.val-t) 0
    rw [dist_zero_right]
    have hz := mem_closedBall_zero_iff.mp z.property
    have ht' : 3 ≤ ‖t‖ := not_lt.mp (mt mem_ball_zero_iff.mpr ht)
    have h := norm_sub_le z.val (z.val-t)
    rw [sub_sub_cancel] at h
    linarith
  simp only [extend,cut.zero_of_le_dist hu,zero_smul,norm_zero,mul_zero,
    Set.indicator_of_notMem ht,zero_mul,le_refl]

/-- A bounded linear Cauchy solver with continuous output on the
closed unit disk. The input values are extended radially with a cutoff. -/
def solver : C(↥Disk,ℂ) →L[ℂ] C(↥Disk,ℂ) :=
  LinearMap.mkContinuous
    ({ toFun := sol
       map_add' := by
         intro u v
         ext z
         change (∫ t, cauchyKernel t * extend (u+v) (z.val-t)) =
           (∫ t, cauchyKernel t * extend u (z.val-t)) +
           (∫ t, cauchyKernel t * extend v (z.val-t))
         rw [← integral_add (int_extend u z.val) (int_extend v z.val)]
         simp only [extend,ContinuousMap.add_apply,smul_add,mul_add]
       map_smul' := by
         intro c u
         ext z
         change (∫ t, cauchyKernel t * extend (c • u) (z.val-t)) =
           c • (∫ t, cauchyKernel t * extend u (z.val-t))
         rw [← integral_smul]
         apply integral_congr_ae
         filter_upwards with t
         rw [extend,ContinuousMap.smul_apply,smul_comm (cut _),mul_smul_comm]
         rfl } : C(↥Disk,ℂ) →ₗ[ℂ] C(↥Disk,ℂ))
    _ sol_bound

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
