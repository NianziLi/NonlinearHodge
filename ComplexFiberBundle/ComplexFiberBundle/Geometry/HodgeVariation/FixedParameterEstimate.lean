import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : B × ℂ → W} {b : B} {z : ℂ}


def parameter (f : B × ℂ → W) (b v : B) (z : ℂ) := fderiv ℝ f (b,z) (v,0)

theorem local_bound (hf : ContDiffAt ℝ ∞ f (b,z)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (b,z), ‖f p - f (b,p.2) - parameter f b (p.1-b) p.2‖ ≤ ε * ‖p.1-b‖ := by
  have hd := hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hc : ContinuousAt (fun p : B × ℂ => (b,p.2)) (b,z) :=
    continuousAt_const.prodMk continuousAt_snd
  have ht : ContinuousAt (fun p : B × ℂ => (p,(b,p.2))) (b,z) :=
    continuousAt_id.prodMk hc
  have h₁ := (hasStrictFDerivAt_iff_isLittleO.mp hd).def (half_pos hε)
  have hg := hf.continuousAt_fderiv (by simp)
  have h₂ := hg.eventually (Metric.ball_mem_nhds (fderiv ℝ f (b,z)) (half_pos hε))
  filter_upwards [ht.eventually h₁,hc.eventually h₂] with p hp hp'
  let d := fderiv ℝ f (b,z)
  let d' := fderiv ℝ f (b,p.2)
  let v : B × ℂ := (p.1-b,0)
  have he : p - (b,p.2) = v := by exact Prod.ext rfl (sub_self p.2)
  have hv : ‖v‖ = ‖p.1-b‖ := by simp [v,Prod.norm_def]
  have h₃ : ‖f p - f (b,p.2) - d v‖ ≤ ε / 2 * ‖p.1-b‖ := by
    change ‖f p - f (b,p.2) - d (p - (b,p.2))‖ ≤ ε / 2 * ‖p - (b,p.2)‖ at hp
    rwa [he,hv] at hp
  have h₄ : ‖d - d'‖ ≤ ε / 2 := by
    have h₄ : dist d' d < ε / 2 := hp'
    rw [← dist_eq_norm,dist_comm]
    exact h₄.le
  calc
    _ = ‖f p - f (b,p.2) - d v + (d - d') v‖ := by
      change ‖f p - f (b,p.2) - d' v‖ = _
      rw [sub_apply]
      congr 1
      abel
    _ ≤ ‖f p - f (b,p.2) - d v‖ + ‖(d - d') v‖ := norm_add_le _ _
    _ ≤ ε / 2 * ‖p.1-b‖ + ε / 2 * ‖p.1-b‖ := by
      refine add_le_add h₃ (((d - d').le_opNorm v).trans ?_)
      rw [hv]
      exact mul_le_mul_of_nonneg_right h₄ (norm_nonneg _)
    _ = _ := by rw [← add_mul,add_halves]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.CompactJet
end
