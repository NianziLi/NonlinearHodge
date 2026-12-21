import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDiskParameters
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

open LocalDolbeault
set_option maxHeartbeats 2400000


local notation "L" => ContinuousLinearMap.mul ℝ ℂ

theorem transform_smooth {q : ℂ → ℂ} {z : ℂ} (hq : Continuous q) (hk : HasCompactSupport q)
    (hs : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ q w) :
    ContDiffAt ℝ ∞ (transform cauchyKernel q) z := by
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp hs
  let χ : ContDiffBump z := ⟨R/4,R/2,by positivity,by linarith⟩
  let u := fun x => χ x • q x
  have hu : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball z R
    · exact χ.contDiff.contDiffAt.smul (show ContDiffAt ℝ ∞ q x from h hx)
    have ht : χ.rOut < dist x z := by
      change R/2 < dist x z
      linarith only [not_lt.mp (mt mem_ball.mpr hx),hR]
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_id.dist (continuousAt_const (y := z))
      (lt_mem_nhds ht)] with y hy
    change χ.rOut < dist y z at hy
    rw [show u y = χ y • q y from rfl,χ.zero_of_le_dist hy.le,zero_smul]
  have huv : HasCompactSupport u := χ.hasCompactSupport.smul_right
  have h₀ : ∀ᶠ w in 𝓝 z, (q - u) w = 0 := by
    filter_upwards [closedBall_mem_nhds z χ.rIn_pos] with w hw
    simp [u,χ.one_of_mem_closedBall hw]
  have hc := hq.sub hu.continuous
  have hck := hk.sub huv
  have hv : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (transform cauchyKernel (q-u)) w :=
    (eventually_eventually_nhds.mpr h₀).mono (fun _ hh => away hc hck hh)
  have ha : AnalyticAt ℂ (transform cauchyKernel (q-u)) z := by
    obtain ⟨s,h₁,h₂,h₃⟩ := _root_.mem_nhds_iff.mp hv
    exact (show DifferentiableOn ℂ (transform cauchyKernel (q-u)) s from
      fun w hw => (show DifferentiableAt ℂ _ w from h₁ hw).differentiableWithinAt).analyticOnNhd
      h₂ z h₃
  have he : transform cauchyKernel q = transform cauchyKernel u +
      transform cauchyKernel (q-u) := by
    funext x
    change (∫ t, cauchyKernel t * q (x-t)) =
      (∫ t, cauchyKernel t * u (x-t)) + ∫ t, cauchyKernel t * (q (x-t) - u (x-t))
    rw [← integral_add
      (show Integrable (fun t => cauchyKernel t * u (x-t)) volume from
        huv.convolutionExists_right L locallyIntegrable_cauchyKernel hu.continuous x)
      (show Integrable (fun t => cauchyKernel t * (q (x-t) - u (x-t))) volume from
        hck.convolutionExists_right L locallyIntegrable_cauchyKernel hc x)]
    simp only [mul_sub,add_sub_cancel]
  rw [he]
  exact (huv.contDiff_convolution_right L locallyIntegrable_cauchyKernel hu).contDiffAt.add
    (ha.contDiffAt.restrict_scalars ℝ)

theorem dbar_transport {g w f : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hw : DifferentiableAt ℂ w z)
    (hf : DifferentiableAt ℝ f (w z)) :
    dbar (fun t => g t * f (w t)) z 1 =
      (g z * star (deriv w z)) * dbar f (w z) 1 := by
  have ha := (ContinuousLinearMap.mul ℂ ℂ).differentiableAt.comp z hg
  have h := dbar_frame ha (hf.comp z (hw.restrictScalars ℝ)) 1
  rw [dbar_comp_holomorphic hf hw] at h
  have hs := antiPart_smul (fderiv ℝ f (w z)) (deriv w z) 1
  rw [smul_eq_mul,mul_one] at hs
  change dbar (fun t => g t * f (w t)) z 1 =
    g z * dbar f (w z) (deriv w z) at h
  rw [h,show dbar f (w z) (deriv w z) = star (deriv w z) * dbar f (w z) 1 from hs,mul_assoc]

theorem hol_difference {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (he : dbar f z 1 = dbar g z 1) :
    DifferentiableAt ℂ (fun w => f w - g w) z := by
  apply differentiableAt_of_dbar_eq_zero (hf.sub hg)
  ext v
  change antiPart (fderiv ℝ (fun w => f w - g w) z) v = 0
  rw [fderiv_fun_sub hf hg]
  have hf' := antiPart_smul (fderiv ℝ f z) v 1
  have hg' := antiPart_smul (fderiv ℝ g z) v 1
  rw [smul_eq_mul,mul_one] at hf' hg'
  have ht := hf'.trans ((congrArg ((starRingEnd ℂ) v • ·) he).trans hg'.symm)
  rw [show ∀ M N : ℂ →L[ℝ] ℂ, antiPart (M-N) v = antiPart M v - antiPart N v from by
    intro M N
    simp only [antiPart_apply,sub_apply,smul_eq_mul]
    ring,ht,sub_self]

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
