import NonlinearBKNMorphism.Examples.Subfibrations.HiggsGradient
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
/-!
# Convergence of first derivatives
Local uniform convergence of a sequence of scalar functions together with
their Laplacians is enough to recover the derivative of the limit.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Complex InnerProductSpace Laplacian Metric
open scoped ContDiff Topology Uniformity

namespace Planar


variable {U : Set ℂ} {u : ℕ → ℂ → ℝ} {f g : ℂ → ℝ}

/-- Uniform Cauchy estimate on the concentric half-disk. -/
theorem derivative_cauchy {x : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ∀ n z, z ∈ ball x R → ContDiffAt ℝ ∞ (u n) z)
    (hl : UniformCauchySeqOn u atTop (ball x R))
    (hd : UniformCauchySeqOn (fun n => Δ (u n)) atTop (ball x R)) :
    UniformCauchySeqOn (fun n => fderiv ℝ (u n)) atTop (ball x (R/2)) := by
  refine Metric.uniformCauchySeqOn_iff.mpr ?_
  intro ε hε
  let C := 8 / (R/2) + 2*(R/2)
  have hC : 0 < C := by unfold C; positivity
  let δ := (ε/2) / C
  have hδ : 0 < δ := div_pos (half_pos hε) hC
  obtain ⟨i,hi⟩ := Metric.uniformCauchySeqOn_iff.mp hl δ hδ
  obtain ⟨j,hj⟩ := Metric.uniformCauchySeqOn_iff.mp hd δ hδ
  refine ⟨max i j, ?_⟩
  intro m hm n hn y hy
  have hsub : ball y (R/2) ⊆ ball x R := by
    intro z hz
    apply mem_ball.mpr
    exact (dist_triangle z y x).trans_lt (by linarith [mem_ball.mp hy,mem_ball.mp hz])
  have hmn (z : ℂ) (hz : z ∈ ball y (R/2)) :
      ContDiffAt ℝ ∞ (u m - u n) z :=
    (hu m z (hsub hz)).sub (hu n z (hsub hz))
  have hb (z : ℂ) (hz : z ∈ ball y (R/2)) :
      |(u m - u n) z| ≤ δ ∧ |Δ (u m - u n) z| ≤ δ := by
    have hz' := hsub hz
    have hv := hi m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn) z hz'
    have hw := hj m (le_trans (le_max_right _ _) hm) n (le_trans (le_max_right _ _) hn) z hz'
    rw [((hu m z hz').of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).laplacian_sub
      ((hu n z hz').of_le (by simp))]
    exact ⟨by simpa [Real.dist_eq] using hv.le, by simpa [Real.dist_eq] using hw.le⟩
  have hy' := hsub (mem_ball_self (half_pos hR))
  rw [dist_eq_norm, ← fderiv_sub ((hu m y hy').differentiableAt (by simp))
    ((hu n y hy').differentiableAt (by simp))]
  refine (gradient_estimate (half_pos hR) hδ.le hmn hb).trans_lt ?_
  change C * (ε / 2 / C) < ε
  rwa [mul_div_cancel₀ _ hC.ne', half_lt_self_iff]


theorem derivative_limit_local {x : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ∀ n z, z ∈ ball x R → ContDiffAt ℝ ∞ (u n) z)
    (hl : TendstoUniformlyOn u f atTop (ball x R))
    (hd : TendstoUniformlyOn (fun n => Δ (u n)) g atTop (ball x R)) :
    (∀ z ∈ ball x (R/2), DifferentiableAt ℝ f z) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ f) atTop (ball x (R/2)) := by
  have hc := derivative_cauchy hR hu hl.uniformCauchySeqOn hd.uniformCauchySeqOn
  have he (z : ℂ) (hz : z ∈ ball x (R/2)) :
      ∃ D, Tendsto (fun n => fderiv ℝ (u n) z) atTop (𝓝 D) :=
    cauchySeq_tendsto_of_complete (hc.cauchySeq hz)
  choose! D hD using he
  have hd' := hc.tendstoUniformlyOn_of_tendsto hD
  have hs : ball x (R/2) ⊆ ball x R := ball_subset_ball (half_le_self hR.le)
  have hf (z : ℂ) (hz : z ∈ ball x (R/2)) : HasFDerivAt f (D z) z :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hd'
      (fun n y hy => ((hu n y (hs hy)).differentiableAt (by simp)).hasFDerivAt)
      (fun _ hy => hl.tendsto_at (hs hy)) hz
  exact ⟨fun z hz => (hf z hz).differentiableAt, hd'.congr_right (fun z hz => (hf z hz).fderiv.symm)⟩

/-- In the plane, convergence of the function and its Laplacian implies local
uniform convergence of its derivative. The right hand side need only be continuous. -/
theorem derivative_limit (hU : IsOpen U)
    (hu : ∀ n z, z ∈ U → ContDiffAt ℝ ∞ (u n) z)
    (hl : TendstoLocallyUniformlyOn u f atTop U)
    (hd : TendstoLocallyUniformlyOn (fun n => Δ (u n)) g atTop U) :
    (∀ z ∈ U, DifferentiableAt ℝ f z) ∧
      TendstoLocallyUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ f) atTop U := by
  have h (x : ℂ) (hx : x ∈ U) :
      DifferentiableAt ℝ f x ∧ ∃ t ∈ 𝓝[U] x,
        TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fderiv ℝ f) atTop t := by
    obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
    have hc := isCompact_closedBall x R
    have hm := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hl _ hsub hc
    have hn := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hd _ hsub hc
    obtain ⟨hf,hd'⟩ := derivative_limit_local hR
      (fun n z hz => hu n z (hsub (ball_subset_closedBall hz)))
      (hm.mono ball_subset_closedBall) (hn.mono ball_subset_closedBall)
    exact ⟨hf _ (mem_ball_self (half_pos hR)),_,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hR)),hd'⟩
  refine ⟨fun x hx => (h x hx).1, Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
  intro ε hε x hx
  obtain ⟨t,ht,hf⟩ := (h x hx).2
  exact ⟨t,ht,Metric.tendstoUniformlyOn_iff.mp hf ε hε⟩


end Planar
end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

