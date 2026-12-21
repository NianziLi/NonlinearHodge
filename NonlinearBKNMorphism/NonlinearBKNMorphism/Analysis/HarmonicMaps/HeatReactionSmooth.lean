import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatKernelFamilies
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith

noncomputable section
open Set Metric
open scoped ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E Z F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Cut the spatial coordinate off beyond the support of an outer multiplier.
This preserves the reaction even when evaluating it at the zero coordinate
would give a nonzero result. -/
private theorem reactionCoordinates {N : E → Z → F}
    {c : E} {r : ℝ} (hs : ∀ x ∉ ball c r, ∀ z, N x z = 0) :
    ∃ q : E → ℝ × E, ContDiff ℝ ∞ q ∧
      (∃ B : ℝ, ∀ x : E, B ≤ ‖x‖ → q x = 0) ∧
      ∀ x z, (q x).1 • N (q x).2 z = N x z := by
  let d := |r| + 1
  have hd : 0 < d := by unfold d; positivity
  have hr : r ≤ d := by unfold d; linarith [le_abs_self r]
  let χ : ContDiffBump c := ⟨d,d+1,hd,by linarith⟩
  let ψ : ContDiffBump c := ⟨d+1,d+2,by linarith,by linarith⟩
  refine ⟨fun x => (χ x,ψ x • x), χ.contDiff.prodMk (ψ.contDiff.smul contDiff_id), ?_, ?_⟩
  · refine ⟨d+2+‖c‖,?_⟩
    intro x hx
    have hdist : d+2 ≤ dist x c := by
      have he := dist_triangle x c 0
      rw [dist_zero_right,dist_zero_right] at he
      linarith
    have h₁ := χ.zero_of_le_dist (by change d+1 ≤ dist x c; linarith)
    have h₂ := ψ.zero_of_le_dist hdist
    exact Prod.ext h₁ (by change ψ x • x = 0; rw [h₂, zero_smul])
  · intro x z
    change χ x • N (ψ x • x) z = N x z
    by_cases hin : dist x c < r
    · have h₁ := χ.one_of_mem_closedBall (mem_closedBall.mpr (hin.le.trans hr))
      have h₂ := ψ.one_of_mem_closedBall (mem_closedBall.mpr
        (by change dist x c ≤ d+1; linarith))
      rw [h₁,h₂,one_smul,one_smul]
    have hz := hs x (fun h => hin (mem_ball.mp h)) z
    rcases le_total (d+1) (dist x c) with h|h
    · rw [χ.zero_of_le_dist h,zero_smul,hz]
    · rw [ψ.one_of_mem_closedBall (mem_closedBall.mpr h),one_smul,hz,smul_zero]

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- A spatially supported smooth reaction preserves smooth dependence
of translated fields in the uniform norm. -/
theorem reactionSmooth {N : E → Z → F} (hN : ContDiff ℝ ∞ (Function.uncurry N))
    {c : E} {r : ℝ} (hs : ∀ x ∉ ball c r, ∀ z, N x z = 0)
    {u : ℝ × E → Z}
    (hu : SmoothBoundedFamily (fun a : E => fun p : ℝ × E => u (p.1,p.2+a))) :
    SmoothBoundedFamily (fun a : E => fun p : ℝ × E => N (p.2+a) (u (p.1,p.2+a))) := by
  obtain ⟨q,hq,ht,h⟩ := reactionCoordinates hs
  have hv := smoothTranslation q hq ⟨0,ht⟩ (continuous_snd : Continuous (@Prod.snd ℝ E))
  let G := fun s : (ℝ × E) × Z => s.1.1 • N s.1.2 s.2
  have hG : ContDiff ℝ ∞ G :=
    contDiff_fst.fst.smul (hN.comp (contDiff_fst.snd.prodMk contDiff_snd))
  obtain ⟨U,hU,he⟩ := (hv.pair hu).map G hG
  exact ⟨U,hU,fun a p => (he a p).trans (h _ _)⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
