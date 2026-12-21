import NonlinearBKNMorphism.Examples.Subfibrations.HiggsLocalPoisson
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CauchyGreenPrimitive
import Batteries.Tactic.OpenPrivate

/-!
# Local solutions by two applications of the Cauchy–Green operator
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Complex InnerProductSpace Laplacian NonlinearHodge.PaperGeometry
open scoped Topology ContDiff ContinuousMap ComplexConjugate

open private Centers.levi_identity from NonlinearBKNMorphism.Examples.Subfibrations.HiggsCurveCurvature

private theorem dbar_one (f : ℂ → ℂ) (z : ℂ) :
    LocalDolbeault.dbar f z 1 = diff I f z := by
  rw [LocalDolbeault.dbar,LocalDolbeault.antiPart_apply,diff,div_eq_inv_mul]
  simp only [smul_eq_mul,mul_one]

private theorem diff_conj {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    diff (-I) (fun w => conj (f w)) z = conj (diff I f z) := by
  have he : fderiv ℝ (fun w => conj (f w)) z =
      conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) :=
    (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      (hf.differentiableAt (by simp)).hasFDerivAt).fderiv
  simp [diff,he,show conj (2 : ℂ) = 2 by rw [show (2 : ℂ) = 1+1 by norm_num, map_add, map_one]]

theorem local_laplacian {U : Set ℂ} (ho : IsOpen U) {F : ℂ → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) {z : ℂ} (hz : z ∈ U) :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ ∀ᶠ w in 𝓝 z, Δ f w = 2 * F w := by
  obtain ⟨r,hr,_,g,hg,eg⟩ := CauchyGreen.local_primitive ho
    (ofRealCLM.contDiff.comp_contDiffOn hF) hz
  have hc : ContDiff ℝ ∞ (fun w => conj (g w)) := conjCLE.toContinuousLinearMap.contDiff.comp hg
  obtain ⟨s,hs,_,u,hu,eu⟩ := CauchyGreen.local_primitive Metric.isOpen_ball hc.contDiffOn
    (Metric.mem_ball_self (x := z) hr)
  let v := fun w => conj (u w)
  have hv : ContDiff ℝ ∞ v := conjCLE.toContinuousLinearMap.contDiff.comp hu
  have hvr : ContDiff ℝ ∞ (fun w => (v w).re) := by
    exact (show ContDiff ℝ ∞ (reCLM ∘ v) from reCLM.contDiff.comp hv)
  refine ⟨(2 : ℝ)⁻¹ • (fun w => (v w).re),contDiff_const.smul hvr,?_⟩
  filter_upwards [Metric.ball_mem_nhds _ hr,Metric.ball_mem_nhds _ hs] with w hw hw'
  have he : diff (-I) v =ᶠ[𝓝 w] g := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw'] with t ht
    change diff (-I) (fun a => conj (u a)) t = _
    rw [diff_conj hu.contDiffAt,← dbar_one,eu t ht,starRingEnd_self_apply]
  have hd : diff I (diff (-I) v) w = diff I g w :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => (L 1 + I * L I) / 2) (he.fderiv_eq (𝕜 := ℝ))
  rw [laplacian_smul _ (hvr.contDiffAt.of_le (by simp)),laplacian_levi hvr.contDiffAt,
    Centers.levi_identity hvr.contDiffAt,Comparison.levi_eq hv.contDiffAt,hd,← dbar_one,
    eg _ hw]
  change (2 : ℝ)⁻¹ * (2 * (2 * (↑(F w) : ℂ).re)) = _
  rw [ofReal_re]
  ring

theorem Density.local_solution {S ι : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    {E : Bundle S ι} {F : ι → ℂ → ℝ} (hF : E.Density F) (x : S) :
    ∃ p : C(S,ℝ), ∀ᶠ y in 𝓝 x, E.SolvesAt F p y := by
  obtain ⟨i,hi⟩ := E.cover x
  obtain ⟨f,hf,he⟩ := local_laplacian (F := F i) (E.e i).open_target
    (fun z hz => (hF.smooth _ _ hz).contDiffWithinAt) ((E.e i).map_source hi)
  exact hF.local_continuous hi hf.continuous (he.mono fun _ hw => ⟨hf.contDiffAt,hw⟩)

end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle
