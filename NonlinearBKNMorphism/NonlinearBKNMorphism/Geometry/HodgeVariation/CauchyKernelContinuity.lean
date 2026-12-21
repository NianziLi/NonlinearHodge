import NonlinearBKNMorphism.Geometry.HodgeVariation.BoundedDiskCauchySolver
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix


namespace KernelEstimate

def kernel (z t : ℂ) := (cut t : ℂ) * cauchyKernel (z-t)

theorem integrable_kernel (z : ℂ) : Integrable (kernel z) volume := by
  have h : HasCompactSupport (fun t => (cut t : ℂ)) :=
    cut.hasCompactSupport.comp_left (show Complex.ofReal 0 = 0 from Complex.ofReal_zero)
  exact h.convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ)
    (Complex.continuous_ofReal.comp cut.continuous) locallyIntegrable_cauchyKernel z

theorem mass : Continuous (fun z => ∫ t, ‖kernel z t‖) := by
  have hi : LocallyIntegrable (fun t => ‖cauchyKernel t‖) volume := by
    intro t
    obtain ⟨s,hs,h⟩ := locallyIntegrable_cauchyKernel t
    exact ⟨s,hs,h.norm⟩
  have h := cut.hasCompactSupport.continuous_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) cut.continuous hi
  simp only [kernel,norm_mul,Complex.norm_real,Real.norm_of_nonneg cut.nonneg]
  exact h

theorem kernel_limit (z : ℂ) :
    ∀ᵐ t ∂volume, Tendsto (fun w => kernel w t) (𝓝 z) (𝓝 (kernel z t)) := by
  have h₀ : ∀ᵐ t ∂volume, t ∉ ({z} : Set ℂ) := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using (measure_singleton (μ := volume) z)
  filter_upwards [h₀] with t ht
  have he : z - t ≠ 0 := sub_ne_zero.mpr (Ne.symm (show t ≠ z from ht))
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : ContinuousAt (fun w => (Real.pi:ℂ)*(w-t)) z :=
    continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
  exact tendsto_const_nhds.mul (h.inv₀ (mul_ne_zero hπ he)).tendsto

/-- The cutoff kernel depends continuously on the center in L1.
Subtract the moving mass before applying dominated convergence. -/
theorem translate_limit (z : ℂ) :
    Tendsto (fun w => ∫ t, ‖kernel w t - kernel z t‖) (𝓝 z) (𝓝 0) := by
  let F := fun w t => ‖kernel w t - kernel z t‖ - ‖kernel w t‖
  have hi (w : ℂ) : Integrable (F w) volume :=
    ((integrable_kernel w).sub (integrable_kernel z)).norm.sub (integrable_kernel w).norm
  have hd (w t : ℂ) : ‖F w t‖ ≤ ‖kernel z t‖ := by
    rw [Real.norm_eq_abs,abs_le]
    unfold F
    constructor
    · linarith only [norm_sub_norm_le (kernel w t) (kernel z t)]
    · linarith only [norm_sub_le (kernel w t) (kernel z t)]
  have hl : ∀ᵐ t ∂volume, Tendsto (fun w => F w t) (𝓝 z) (𝓝 (F z t)) := by
    filter_upwards [kernel_limit z] with t ht
    exact (ht.sub tendsto_const_nhds).norm.sub ht.norm
  have hm := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := F z) _ (Eventually.of_forall fun w => (hi w).aestronglyMeasurable)
    (Eventually.of_forall fun w => Eventually.of_forall (hd w)) (integrable_kernel z).norm hl
  have hc := hm.add (mass.tendsto z)
  have he (w : ℂ) : (∫ t, F w t) + (∫ t, ‖kernel w t‖) =
      ∫ t, ‖kernel w t - kernel z t‖ := by
    rw [← integral_add (hi w) (integrable_kernel w).norm]
    simp only [F,sub_add_cancel]
  simpa only [he,sub_self,norm_zero,integral_zero] using hc

end KernelEstimate

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
