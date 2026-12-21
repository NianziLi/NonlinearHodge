import NonlinearBKNMorphism.Geometry.HodgeVariation.BoundedDiskCauchySolver
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

local notation "L" => ContinuousLinearMap.mul ℝ ℂ

variable {g : ℂ → ℂ} {z : ℂ}

/-- Away from the support, the transform of merely continuous data
is holomorphic. -/
theorem away (hg : Continuous g) (hk : HasCompactSupport g)
    (hz : ∀ᶠ w in 𝓝 z, g w = 0) :
    DifferentiableAt ℂ (transform cauchyKernel g) z := by
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp hz
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hd {t x : ℂ} (ht : g t ≠ 0) (hx : x ∈ ball z r) : r ≤ ‖x-t‖ := by
    have h₁ : R ≤ dist t z := not_lt.mp (fun h' => ht (h h'))
    rw [← dist_eq_norm,dist_comm x t]
    linarith only [dist_triangle t x z,h₁,mem_ball.mp hx,show 2*r = R by unfold r;ring]
  let F := fun x t : ℂ => cauchyKernel (x-t) * g t
  let D := fun x t : ℂ => (-(Real.pi : ℂ) / (((Real.pi:ℂ)*(x-t))^2)) * g t
  have hc (x : ℂ) : Integrable (F x) volume :=
    hk.convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ).flip hg locallyIntegrable_cauchyKernel x
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hm : AEStronglyMeasurable (D z) volume := by
    have hm : Continuous (D z) := by
      rw [continuous_iff_continuousAt]
      intro t
      by_cases ht : t = z
      · subst t
        apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
        filter_upwards [hz] with v hv
        simp only [D,hv,mul_zero]
      have hu : Continuous (fun w => ((Real.pi:ℂ)*(z-w))^2) :=
        (continuous_const.mul (continuous_const.sub continuous_id)).pow 2
      exact (continuousAt_const.div hu.continuousAt
        (pow_ne_zero 2 (mul_ne_zero hπ (sub_ne_zero.mpr (Ne.symm ht))))).mul hg.continuousAt
    exact hm.aestronglyMeasurable
  let M := ‖(Real.pi : ℂ)‖ / (‖(Real.pi : ℂ)‖ * r) ^ 2
  have hb (t : ℂ) (x : ℂ) (hx : x ∈ ball z r) : ‖D x t‖ ≤ M * ‖g t‖ := by
    by_cases ht : g t = 0
    · simp [D,ht]
    unfold D
    rw [norm_mul,norm_div,norm_neg,norm_pow,norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hd ht hx)
        (norm_nonneg _)) 2)
  have hf (t : ℂ) (x : ℂ) (hx : x ∈ ball z r) :
      HasDerivAt (fun x => F x t) (D x t) x := by
    by_cases ht : g t = 0
    · simpa only [F,D,ht,mul_zero] using hasDerivAt_const x (0:ℂ)
    have he := (norm_pos_iff.mp (hr.trans_le (hd ht hx)))
    have hu := (((hasDerivAt_id' x).sub_const t).const_mul (Real.pi : ℂ)).inv
      (mul_ne_zero hπ he)
    simpa only [F,D,cauchyKernel,mul_one,Pi.inv_apply] using hu.mul_const (g t)
  have hi : Integrable (fun t => M * ‖g t‖) volume :=
    (hg.integrable_of_hasCompactSupport hk).norm.const_mul _
  have ha := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (bound := fun t => M * ‖g t‖) (x₀ := z) (F := F) (F' := D)
    (ball_mem_nhds z hr) (Eventually.of_forall (fun x => (hc x).aestronglyMeasurable))
    (hc z) hm (Eventually.of_forall hb) hi (Eventually.of_forall hf)).2
  have hfix : (fun x => ∫ t, F x t) = transform cauchyKernel g := by
    funext x
    exact (convolution_eq_swap (μ := volume) (f := cauchyKernel) (g := g) (x := x) L).symm
  rw [hfix] at ha
  exact ha.differentiableAt

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
