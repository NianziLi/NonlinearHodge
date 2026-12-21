import NonlinearBKNMorphism.Geometry.HarmonicMetric.FlatFubiniStudy

/-!
# The Hessian of the logarithmic potential on the projective line
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace NonlinearBKNMorphism.Polarized.Jumping.FlatFS

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 256

def potential (a b : ℝ) (x : Z) := a + b * Real.log (denom x)

theorem potential_smooth (a b : ℝ) : ContDiff ℝ ∞ (potential a b) :=
  contDiff_const.add (contDiff_const.mul (smooth.log (fun x => (pos x).ne')))

theorem potential_deriv (a b : ℝ) (x v : Z) :
    fderiv ℝ (potential a b) x v = b * (2 * dot x v / denom x) := by
  have h := (along (smooth.differentiable (by simp) x) v).log (by simpa using (pos x).ne')
  rw [(along ((potential_smooth a b).differentiable (by simp) x) v).unique
    ((h.const_mul b).const_add a)]
  simp [denominator_deriv]

theorem potential_hessian (a b : ℝ) (x v w : Z) :
    fderiv ℝ (fderiv ℝ (potential a b)) x v w =
      b * ((2 * dot v w * denom x - 2 * dot x w * (2 * dot x v)) / denom x ^ 2) := by
  have hs : ContDiff ℝ ∞ (fderiv ℝ (potential a b)) :=
    (potential_smooth a b).fderiv_right (by simp)
  have h := along (hs.differentiable (by simp) x) v
  have hw := h.clm_apply (hasDerivAt_const (0:ℝ) w)
  simp only [potential_deriv, map_zero, add_zero] at hw
  have hr : HasDerivAt (fun s : ℝ => dot (x + s • v) w) (dot v w) 0 := by
    have e : (fun s : ℝ => dot (x + s • v) w) = fun s => dot x w + s * dot v w := by
      funext s
      simp [dot]
      ring
    rw [e]
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (dot v w)).const_add (dot x w)
  have h' := (((hr.const_mul 2).div (along (smooth.differentiable (by simp) x) v)
    (by simpa using (pos x).ne')).const_mul b)
  simpa [denominator_deriv] using hw.unique h'

theorem curv_potential (a b : ℝ) (x v w : Z) :
    curv (potential a b) x v w = 2 * b / denom x ^ 2 * area 1 v w := by
  rw [curv_apply,potential_hessian,potential_hessian]
  have h := (pos x).ne'
  field_simp
  simp [dot,area_apply,denom]
  ring

theorem curv_log_denom (x v w : Z) :
    curv (fun z => Real.log (denom z)) x v w = 2 / denom x ^ 2 * area 1 v w := by
  rw [← show potential 0 1 = (fun z => Real.log (denom z)) from by ext z; simp [potential]]
  simpa using curv_potential 0 1 x v w

end NonlinearBKNMorphism.Polarized.Jumping.FlatFS

