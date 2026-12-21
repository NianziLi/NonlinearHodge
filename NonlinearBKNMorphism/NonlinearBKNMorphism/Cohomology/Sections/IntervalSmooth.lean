import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Smooth parameter integrals along the unit interval

For a smooth family on a product, the derivative with respect to the
parameter is computed using the tangent vector with zero time component.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Set MeasureTheory
open scoped ContDiff Interval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : ℝ × E → F}

private theorem swap_interval (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun x t => f (t,x)) (U ×ˢ [[(0 : ℝ),1]]) :=
  hf.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ h => ⟨mem_univ _,h.1⟩)

/-- Smoothness of the time integral on the open parameter domain. -/
theorem contDiffOn_unitInterval (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, f (t,x)) U :=
  (swap_interval hf).parametric_intervalIntegral ho

/-- Differentiation of the time integral in a parameter direction. -/
theorem fderiv_unitInterval (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U))
    (x : E) (hx : x ∈ U) (v : E) :
    fderiv ℝ (fun z => ∫ t in (0 : ℝ)..1, f (t,z)) x v =
      ∫ t in (0 : ℝ)..1, fderiv ℝ f (t,x) (0,v) := by
  let L : E →L[ℝ] ℝ × E := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have hs (t : ℝ) : ContDiffAt ℝ ∞ f (t,x) :=
    hf.contDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨mem_univ _,hx⟩)
  have he (t : ℝ) :
      fderiv ℝ (fun z => f (t,z)) x = (fderiv ℝ f (t,x)).comp L := by
    exact (((hs t).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))).fderiv
  have hc : Continuous fun t : ℝ => (fderiv ℝ f (t,x)).comp L := by
    rw [continuous_iff_continuousAt]
    intro t
    have htx : ContinuousAt (fun t : ℝ => (t,x)) t := continuousAt_id.prodMk continuousAt_const
    have ha : ContinuousAt (fun r : ℝ => fderiv ℝ f (r,x)) t :=
      ((hs t).continuousAt_fderiv (by simp)).comp (f := fun r : ℝ => (r,x)) htx
    exact ha.clm_comp (continuousAt_const (y := L))
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (ho.mem_nhds hx) ((swap_interval hf).of_le (by simp))
  rw [hd.fderiv]
  simp_rw [he]
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _) v]
  rfl

end NonlinearBKNMorphism.Bochner

