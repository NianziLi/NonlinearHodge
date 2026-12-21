import NonlinearBKNMorphism.Geometry.HodgeVariation.CauchyTransformAway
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

open LocalDolbeault

theorem local_transform (hg : Continuous g) (hk : HasCompactSupport g)
    (hz : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 g w) :
    DifferentiableAt ℝ (transform cauchyKernel g) z ∧
      dbar (transform cauchyKernel g) z 1 = g z := by
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp hz
  let χ : ContDiffBump z := ⟨R/4,R/2,by positivity,by linarith⟩
  let u := fun x => χ x • g x
  have hu : ContDiff ℝ 1 u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball z R
    · have hc : ContDiff ℝ 1 (⇑χ) := χ.contDiff
      exact hc.contDiffAt.smul (show ContDiffAt ℝ 1 g x from h hx)
    have ht : χ.rOut < dist x z := by
      change R/2 < dist x z
      linarith only [not_lt.mp (mt mem_ball.mpr hx),hR]
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_id.dist (continuousAt_const (y := z))
      (lt_mem_nhds ht)] with y hy
    change χ.rOut < dist y z at hy
    rw [show u y = χ y • g y from rfl,χ.zero_of_le_dist (le_of_lt hy),zero_smul]
  have huv : HasCompactSupport u := χ.hasCompactSupport.smul_right
  have h₀ : ∀ᶠ w in 𝓝 z, u w = g w := by
    filter_upwards [closedBall_mem_nhds z χ.rIn_pos] with w hw
    simp only [u,χ.one_of_mem_closedBall hw,one_smul]
  have hv := away (hg.sub hu.continuous) (hk.sub huv)
    (h₀.mono fun _ hw => sub_eq_zero.mpr hw.symm)
  have hs : transform cauchyKernel g = transform cauchyKernel u +
      transform cauchyKernel (g - u) := by
    funext x
    change (∫ t, cauchyKernel t * g (x-t)) =
      (∫ t, cauchyKernel t * u (x-t)) + ∫ t, cauchyKernel t * (g (x-t) - u (x-t))
    rw [← integral_add
      (show Integrable (fun t => cauchyKernel t * u (x-t)) volume from
        huv.convolutionExists_right L locallyIntegrable_cauchyKernel hu.continuous x)
      (show Integrable (fun t => cauchyKernel t * (g (x-t) - u (x-t))) volume from
        (hk.sub huv).convolutionExists_right L locallyIntegrable_cauchyKernel
          (hg.sub hu.continuous) x)]
    simp only [mul_sub,add_sub_cancel]
  have hd : DifferentiableAt ℝ (transform cauchyKernel u) z :=
    (huv.hasFDerivAt_convolution_right L locallyIntegrable_cauchyKernel hu z).differentiableAt

  rw [hs]
  refine ⟨hd.add (hv.restrictScalars ℝ),?_⟩
  have hf := dbar_sub_holomorphic hd hv.neg
  simp only [Pi.neg_apply,sub_neg_eq_add] at hf
  change dbar (fun x => transform cauchyKernel u x + transform cauchyKernel (g-u) x) z 1 = g z
  rw [hf,dbar_cauchy_eq u hu huv z,h₀.self_of_nhds]
/-- Subtract the Cauchy correction. Smoothness is only used
strictly inside the disk. No derivative bounds at the boundary
are required. -/
theorem corrected {f : ℂ → ℂ} {q : C(↥Disk,ℂ)} {z : ℂ}
    (hf : DifferentiableAt ℝ f z)
    (hq : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 (extend q) w)
    (he : dbar f z 1 = extend q z) :
    DifferentiableAt ℂ (fun w => f w - transform cauchyKernel (extend q) w) z := by
  obtain ⟨hd,hh⟩ := local_transform (extend_continuous q) (extend_compact q) hq
  refine differentiableAt_of_dbar_eq_zero (hf.sub hd) ?_
  have h₁ : dbar f z = dbar (transform cauchyKernel (extend q)) z := by
    ext v
    unfold dbar
    have h₂ := antiPart_smul (fderiv ℝ f z) v 1
    have h₃ := antiPart_smul (fderiv ℝ (transform cauchyKernel (extend q)) z) v 1
    rw [smul_eq_mul,mul_one] at h₂ h₃
    exact h₂.trans ((congrArg ((starRingEnd ℂ) v • ·) (he.trans hh.symm)).trans h₃.symm)
  ext v
  change antiPart (fderiv ℝ (fun w => f w - transform cauchyKernel (extend q) w) z) v = 0
  rw [fderiv_fun_sub hf hd]
  have h₂ := congrArg (fun D : ℂ →L[ℝ] ℂ => D v) h₁
  unfold dbar at h₂
  change antiPart (fderiv ℝ f z) v = antiPart (fderiv ℝ (transform cauchyKernel (extend q)) z) v at h₂
  rw [show ∀ M K : ℂ →L[ℝ] ℂ, antiPart (M-K) v = antiPart M v - antiPart K v from by
    intro M K
    simp only [antiPart_apply,sub_apply,smul_eq_mul]
    ring,h₂,sub_self]

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
