import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatPullbackLaplacian

/-!
# Weighted metric Laplacians

The metric Laplacian of a product of an operator field and a vector
field contains two identical mixed derivatives. These terms involve
only first derivatives and the frame directions. The Christoffel drift
contributes the ordinary first-order product rule.
-/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
open Parabolic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma diff_near {u : E → F} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y := by
  have h : ContDiffAt ℝ 1 u x := hu.of_le (by norm_num)
  filter_upwards [h.eventually (by simp)] with y hy using hy.differentiableAt (by simp)

private lemma diff_first {u : E → F} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (fderiv ℝ u) x :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

private lemma second_apply {T : E → F →L[ℝ] F} {u : E → F} {x : E}
    (hT : ContDiffAt ℝ 2 T x) (hu : ContDiffAt ℝ 2 u x) (v : E) :
    fderiv ℝ (fderiv ℝ (fun z => T z (u z))) x v v =
      T x (fderiv ℝ (fderiv ℝ u) x v v) +
      fderiv ℝ (fderiv ℝ T) x v v (u x) +
      (2:ℝ) • fderiv ℝ T x v (fderiv ℝ u x v) := by
  have he : (fun z => fderiv ℝ (fun y => T y (u y)) z v) =ᶠ[𝓝 x]
      fun z => T z (fderiv ℝ u z v) + fderiv ℝ T z v (u z) := by
    filter_upwards [diff_near hT,diff_near hu] with y h₁ h₂
    rw [fderiv_clm_apply h₁ h₂]
    rfl
  have hv := hasFDerivAt_const (𝕜:=ℝ) v x
  have h₁ := (hT.differentiableAt (by norm_num)).hasFDerivAt
  have h₂ := (hu.differentiableAt (by norm_num)).hasFDerivAt
  have h₃ := (diff_first hT).hasFDerivAt.clm_apply hv
  have h₄ := (diff_first hu).hasFDerivAt.clm_apply hv
  have hp := ((h₁.clm_apply h₄).add (h₃.clm_apply h₂)).congr_of_eventuallyEq he
  have hq := (diff_first (hT.clm_apply hu)).hasFDerivAt.clm_apply hv
  have eq := DFunLike.congr_fun (hq.unique hp) v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add] at eq
  rw [eq,two_smul]
  abel

/-- Product formula for an operator field acting on a vector field.
No derivative of order higher than two is needed. -/
theorem metricLaplacian_apply (g : E → Bil E) (c : Fin (Module.finrank ℝ E) → E)
    {T : E → F →L[ℝ] F} {u : E → F} {x : E}
    (hT : ContDiffAt ℝ 2 T x) (hu : ContDiffAt ℝ 2 u x) :
    metricLaplacian g (fun z => T z (u z)) x c =
      T x (metricLaplacian g u x c) + metricLaplacian g T x c (u x) +
      (2:ℝ) • (∑ i, fderiv ℝ T x (c i) (fderiv ℝ u x (c i))) := by
  unfold metricLaplacian
  simp only [second_apply hT hu,
    fderiv_clm_apply (hT.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num)),
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    Finset.sum_add_distrib, map_add, map_sum, sum_apply, Finset.smul_sum]
  abel

/-- First derivatives commute with a finite sum of twice continuously
differentiable functions. -/
theorem fderiv_fintype_sum {ι : Type*} [Fintype ι] {u : ι → E → F} {x : E}
    (hu : ∀ i, ContDiffAt ℝ 2 (u i) x) :
    fderiv ℝ (fun z => ∑ i, u i z) x = ∑ i, fderiv ℝ (u i) x :=
  fderiv_fun_sum fun i _ => (hu i).differentiableAt (by norm_num)

/-- A common metric and frame give an additive operator on a finite
sum of vector fields. -/
theorem metricLaplacian_sum (g : E → Bil E) (c : Fin (Module.finrank ℝ E) → E)
    {ι : Type*} [Fintype ι] {u : ι → E → F} {x : E}
    (hu : ∀ i, ContDiffAt ℝ 2 (u i) x) :
    metricLaplacian g (fun z => ∑ i, u i z) x c = ∑ i, metricLaplacian g (u i) x c := by
  have he : fderiv ℝ (fun z => ∑ i, u i z) =ᶠ[𝓝 x] fun z => ∑ i, fderiv ℝ (u i) z := by
    have hi : ∀ᶠ y in 𝓝 x, ∀ i, DifferentiableAt ℝ (u i) y :=
      eventually_all.mpr fun i => diff_near (hu i)
    filter_upwards [hi] with y hy using fderiv_fun_sum fun i _ => hy i
  have hdd : fderiv ℝ (fderiv ℝ (fun z => ∑ i, u i z)) x =
      ∑ i, fderiv ℝ (fderiv ℝ (u i)) x := by
    rw [he.fderiv_eq]
    exact fderiv_fun_sum fun i _ => diff_first (hu i)
  simp only [metricLaplacian, hdd, fderiv_fintype_sum hu, sum_apply,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
