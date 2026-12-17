import ComplexFiberBundle.Geometry.KahlerFibrations.CscKVelocityDivergence
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKCurvatureVariation
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
namespace ComplexFiberBundle.Geometry.Mabuchi

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {x : Coord n} {t : ℝ}

open private space_time from ComplexFiberBundle.Geometry.KahlerFibrations.CscKCurvatureVariation

namespace FlatDivergence

variable {W : ℝ → Coord n → Coord n} {Z X : Coord n → Coord n}

private theorem time_partial
    (hW : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 p.2) (t,x)) :
    DifferentiableAt ℝ (fun y => deriv (fun s => W s y) t) x ∧
    HasDerivAt (fun s => rTrace (fderiv ℝ (W s) x))
      (rTrace (fderiv ℝ (fun y => deriv (fun s => W s y) t) x)) t := by
  let H := fun p : ℝ × Coord n => W p.1 p.2
  let e : ℝ × Coord n := (1,0)
  have ht (y : Coord n) : HasDerivAt (fun s : ℝ => (s,y)) e t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have hw := (hW.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)
  have hu : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => W s y) (fderiv ℝ H (t,y) e) t := by
    filter_upwards [(hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).continuousAt.eventually hw] with y hy
    exact (hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (ht y)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ H) (t,x) := hW.fderiv_right (by simp)
  constructor
  · have h := (hd.differentiableAt (by simp)).comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
    apply (h.clm_apply (differentiableAt_const e)).congr_of_eventuallyEq
    exact hu.mono fun _ hy => hy.deriv
  · apply linear_variation (trCLM n)
    exact space_time (h := W) (hW.of_le (by simp)) (hu.mono fun _ hy => hy.differentiableAt.hasDerivAt)

private theorem self_derivative (h : ContDiffAt ℝ ∞ X x) :
    DifferentiableAt ℝ (fun y => fderiv ℝ X y (X y)) x ∧
    rTrace (fderiv ℝ (fun y => fderiv ℝ X y (X y)) x) =
      fderiv ℝ (fun y => rTrace (fderiv ℝ X y)) x (X x) +
      rTrace ((fderiv ℝ X x).comp (fderiv ℝ X x)) := by
  have h₁ := (h.differentiableAt (by simp)).hasFDerivAt
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ X) x := h.fderiv_right (by simp)
  have h₂ := (hd.differentiableAt (by simp)).hasFDerivAt
  have ht := ((trCLM n).hasFDerivAt.comp x h₂).fderiv
  have he : fderiv ℝ (fun y => fderiv ℝ X y (X y)) x =
      fderiv ℝ (fderiv ℝ X) x (X x) + (fderiv ℝ X x).comp (fderiv ℝ X x) := by
    rw [(h₂.clm_apply h₁).fderiv]
    ext v
    simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
    rw [h.isSymmSndFDerivAt (by simp) v (X x),add_comm]
  refine ⟨(h₂.clm_apply h₁).differentiableAt,?_⟩
  rw [he,← trCLM_apply,map_add]
  exact congrArg (fun b => b + rTrace ((fderiv ℝ X x).comp (fderiv ℝ X x)))
    (DFunLike.congr_fun ht (X x)).symm

/-- The derivative of flat divergence commutes with time. For a
self-derivative of a field there is an extra trace of a square. -/
theorem acceleration (hW : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => W p.1 p.2) (t,x))
    (hZ : ContDiffAt ℝ ∞ Z x) :
    deriv (fun s => rTrace (fderiv ℝ (W s) x)) t -
      fderiv ℝ (fun y => rTrace (fderiv ℝ (W t) y)) x (W t x) -
      fderiv ℝ (fun y => rTrace (fderiv ℝ Z y)) x (Z x) =
    rTrace (fderiv ℝ (fun y => deriv (fun s => W s y) t -
      fderiv ℝ (W t) y (W t y) - fderiv ℝ Z y (Z y)) x) +
      rTrace ((fderiv ℝ (W t) x).comp (fderiv ℝ (W t) x)) +
      rTrace ((fderiv ℝ Z x).comp (fderiv ℝ Z x)) := by
  have hs : ContDiffAt ℝ ∞ (W t) x :=
    hW.comp x (f := fun y => (t,y)) (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨h₁,ht⟩ := time_partial (W := W) hW
  obtain ⟨h₂,hw⟩ := self_derivative hs
  obtain ⟨h₃,hz⟩ := self_derivative hZ
  have h₁₂ : DifferentiableAt ℝ
      (fun y => deriv (fun s => W s y) t - fderiv ℝ (W t) y (W t y)) x := h₁.sub h₂
  rw [ht.deriv,fderiv_fun_sub h₁₂ h₃,fderiv_fun_sub h₁ h₂]
  simp only [← trCLM_apply,map_sub] at hw hz ⊢
  rw [hw,hz]
  ring

end FlatDivergence

end ComplexFiberBundle.Geometry.Mabuchi
end
