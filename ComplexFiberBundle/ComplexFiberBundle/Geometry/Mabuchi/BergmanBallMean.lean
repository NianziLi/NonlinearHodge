import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

open Metric

/-- The same unit complex scalar acts in every coordinate. The
product volume is invariant even though Coord has the sup norm. -/
theorem rotation_preserving (a : ℂ) (ha : ‖a‖ = 1) :
    MeasurePreserving (fun z : Coord n => a • z) := by
  have ha₀ : a ≠ 0 := by intro h; simp [h] at ha
  let i : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => a * z
      invFun := fun z => a⁻¹ * z
      left_inv := fun z => inv_mul_cancel_left₀ ha₀ z
      right_inv := fun z => mul_inv_cancel_left₀ ha₀ z
      map_add' := fun x y => mul_add a x y
      map_smul' := by
        intro c z
        simp [Complex.real_smul,mul_left_comm]
      norm_map' := fun z => by simp [ha] }
  exact volume_preserving_pi (ι := Fin n) (α' := fun _ => ℂ) (β' := fun _ => ℂ)
    (f := fun _ => ⇑i) (fun _ => i.measurePreserving)

theorem rotation_embedding (a : ℂ) (ha : ‖a‖ = 1) :
    MeasurableEmbedding (fun z : Coord n => a • z) := by
  have ha₀ : a ≠ 0 := by intro h; simp [h] at ha
  exact (Homeomorph.smulOfNeZero (α := Coord n) a ha₀).toMeasurableEquiv.measurableEmbedding

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_rotation (a : ℂ) (ha : ‖a‖ = 1) (g : Coord n → F) :
    (∫ z, g (a • z)) = ∫ z, g z :=
  (rotation_preserving a ha).integral_comp (rotation_embedding a ha) g

theorem integral_ball_rotation (a : ℂ) (ha : ‖a‖ = 1) (g : Coord n → F) (r : ℝ) :
    (∫ z in ball (0 : Coord n) r, g (a • z)) = ∫ z in ball (0 : Coord n) r, g z := by
  have he : (fun z : Coord n => a • z) ⁻¹' ball (0 : Coord n) r = ball (0 : Coord n) r := by
    ext z
    simp [mem_ball,norm_smul,ha]
  simpa only [he] using (rotation_preserving a ha).setIntegral_preimage_emb
    (rotation_embedding a ha) g (ball 0 r)

theorem integral_closedBall_rotation (a : ℂ) (ha : ‖a‖ = 1) (g : Coord n → F) (r : ℝ) :
    (∫ z in closedBall (0 : Coord n) r, g (a • z)) = ∫ z in closedBall (0 : Coord n) r, g z := by
  have he : (fun z : Coord n => a • z) ⁻¹' closedBall (0 : Coord n) r =
      closedBall (0 : Coord n) r := by
    ext z
    simp [mem_closedBall,norm_smul,ha]
  simpa only [he] using (rotation_preserving a ha).setIntegral_preimage_emb
    (rotation_embedding a ha) g (closedBall 0 r)

open Real

theorem mean_on_orbit (g : Coord n → ℂ) (hg : Differentiable ℂ g) (z : Coord n) :
    (∫ θ in Ioc (0:ℝ) (2 * π), g (circleMap 0 1 θ • z)) = (2 * π) • g 0 := by
  have hd : Differentiable ℂ (fun a : ℂ => g (a • z)) :=
    hg.comp (show Differentiable ℂ (fun a : ℂ => a • z) by fun_prop)
  have h : circleAverage (fun a : ℂ => g (a • z)) 0 1 = g ((0 : ℂ) • z) :=
    hd.diffContOnCl.circleAverage
  rw [circleAverage, intervalIntegral.integral_of_le (by positivity),zero_smul] at h
  rw [← h,smul_inv_smul₀ (by positivity : 2 * π ≠ 0)]

/-- Average first along the complex line through each point. Fubini
and invariance of the domain and volume under a common rotation give
the mean over the coordinate ball. -/
theorem holomorphic_ball_mean_radius (g : Coord n → ℂ) (hg : Differentiable ℂ g) (r : ℝ) :
    (∫ z in ball (0 : Coord n) r, g z) = volume.real (ball (0 : Coord n) r) • g 0 := by
  let f := fun (z : Coord n) (θ : ℝ) => g (circleMap 0 1 θ • z)
  have hc : Continuous (Function.uncurry f) :=
    hg.continuous.comp (((continuous_circleMap 0 1).comp continuous_snd).smul continuous_fst)
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (ball (0 : Coord n) r)).prod (volume.restrict (Ioc (0:ℝ) (2*π)))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod
      isCompact_Icc)).mono_set (Set.prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  have hs := integral_integral_swap hi
  have h1 (z : Coord n) : (∫ θ in Ioc (0:ℝ) (2*π), f z θ) = (2 * π) • g 0 :=
    mean_on_orbit g hg z
  have h2 (θ : ℝ) : (∫ z in ball (0 : Coord n) r, f z θ) =
      ∫ z in ball (0 : Coord n) r, g z :=
    integral_ball_rotation _ (by simp [norm_circleMap_zero]) g r
  simp_rw [h1,h2] at hs
  rw [setIntegral_const,setIntegral_const,Real.volume_real_Ioc, sub_zero,
    max_eq_left (by positivity),smul_comm] at hs
  exact smul_right_injective ℂ (by positivity : 2 * π ≠ 0) hs.symm

theorem holomorphic_ball_mean (g : Coord n → ℂ) (hg : Differentiable ℂ g) :
    (∫ z in ball (0 : Coord n) 1, g z) = volume.real (ball (0 : Coord n) 1) • g 0 :=
  holomorphic_ball_mean_radius g hg 1

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
