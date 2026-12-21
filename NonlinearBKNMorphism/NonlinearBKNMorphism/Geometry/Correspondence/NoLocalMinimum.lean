import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Neighborhoods with no local minimum

A negative second derivative in one fixed direction rules out local
minima throughout a neighborhood. The first derivative gives the
corresponding assertion around regular points.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x : E}

/-- At a local minimum every directional second derivative is nonnegative. -/
theorem hessian_nonneg_at_min (hf : ContDiffAt ℝ 2 f x)
    (hm : IsLocalMin f x) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  let γ (t : ℝ) := x + t • v
  have h₀ : γ 0 = x := by simp [γ]
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const v).const_add x)
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := h₀ ▸ (hγ 0).continuousAt
  let g := f ∘ γ
  let d (t : ℝ) := fderiv ℝ f (γ t) v
  have hg : deriv g =ᶠ[𝓝 0] d := by
    filter_upwards [ht.eventually (hf.eventually (by norm_num))] with t h
    exact (((h.differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt t (hγ t)).deriv
  have hd : HasDerivAt d (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have e := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hγ 0) h₀.symm
    simpa only [map_zero,add_zero] using! e.clm_apply (hasDerivAt_const 0 v)
  have he : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ f) x v v :=
    hg.deriv_eq.trans hd.deriv
  have hmin : IsLocalMin g 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), f (γ 0) ≤ f (γ t)
    rw [h₀]
    exact ht.eventually hm
  have hc : ContinuousAt g 0 := hf.continuousAt.comp_of_eq (hγ 0).continuousAt h₀
  by_contra! hn
  have hmax : IsLocalMax g 0 :=
    isLocalMax_of_deriv_deriv_neg (he.trans_lt hn) hmin.deriv_eq_zero hc
  have hflat : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmin,hmax] with t h₁ h₂
    exact le_antisymm h₂ h₁
  have hz := hflat.deriv.deriv_eq
  simp [he] at hz
  exact hn.ne hz

theorem no_local_min (hf : ContDiffAt ℝ 2 f x) (v : E)
    (hv : fderiv ℝ (fderiv ℝ f) x v v < 0) :
    ∀ᶠ y in 𝓝 x, ¬ IsLocalMin f y := by
  have hc : ContinuousAt (fun y => fderiv ℝ (fderiv ℝ f) y v v) x :=
    (((hf.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).clm_apply continuousAt_const
  have hn : ∀ᶠ y in 𝓝 x, fderiv ℝ (fderiv ℝ f) y v v < 0 :=
    hc (isOpen_Iio.mem_nhds hv)
  filter_upwards [hf.eventually (by norm_num),hn] with y hy hneg
  exact fun h => (hessian_nonneg_at_min hy h v).not_gt hneg

theorem no_local_min_of_regular (hf : ContDiffAt ℝ 1 f x)
    (hne : fderiv ℝ f x ≠ 0) : ∀ᶠ y in 𝓝 x, ¬ IsLocalMin f y := by
  filter_upwards [(hf.continuousAt_fderiv one_ne_zero).eventually_ne hne] with y hy
  exact fun h => hy h.fderiv_eq_zero

end NonlinearBKNMorphism.ProjectiveMonodromy
