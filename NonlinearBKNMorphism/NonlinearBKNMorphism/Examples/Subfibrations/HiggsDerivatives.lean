import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Directional derivatives and the Euclidean Laplacian

We use directional differentiation in the two fixed coordinate directions.
Symmetry of the second derivative implies commutation with the Laplacian.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

open Filter Set Complex InnerProductSpace Laplacian Metric
open scoped ContDiff Topology Uniformity

namespace Planar


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dirDeriv (v : ℂ) (f : ℂ → E) (x : ℂ) : E := fderiv ℝ f x v

variable {x : ℂ} {f g : ℂ → E}

theorem dirDeriv_smooth (v : ℂ) (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (dirDeriv v f) x :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem dirDeriv_congr (v : ℂ) (h : f =ᶠ[𝓝 x] g) :
    dirDeriv v f =ᶠ[𝓝 x] dirDeriv v g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  exact DFunLike.congr_fun hy.fderiv_eq v

theorem dirDeriv_two (v w : ℂ) (h : ContDiffAt ℝ 2 f x) :
    dirDeriv v (dirDeriv w f) x = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hv : HasFDerivAt (dirDeriv w f) ((fderiv ℝ (fderiv ℝ f) x).flip w) x := by
    unfold dirDeriv
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  exact DFunLike.congr_fun hv.fderiv v

theorem dirDeriv_swap (v w : ℂ) (h : ContDiffAt ℝ ∞ f x) :
    dirDeriv v (dirDeriv w f) x = dirDeriv w (dirDeriv v f) x := by
  rw [dirDeriv_two v w (h.of_le (by simp)),dirDeriv_two w v (h.of_le (by simp))]
  exact h.isSymmSndFDerivAt (by simp) v w

theorem laplace_eq_dirDeriv (h : ContDiffAt ℝ 2 f x) :
    Δ f x = dirDeriv 1 (dirDeriv 1 f) x + dirDeriv I (dirDeriv I f) x := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane,dirDeriv_two _ _ h,dirDeriv_two _ _ h]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]


theorem laplace_dirDeriv (v : ℂ) (h : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z) :
    Δ (dirDeriv v f) x = dirDeriv v (Δ f) x := by
  have hx := h.self_of_nhds
  have hs (w : ℂ) :
      dirDeriv w (dirDeriv w (dirDeriv v f)) x =
        dirDeriv v (dirDeriv w (dirDeriv w f)) x := by
    rw [← dirDeriv_swap w v (dirDeriv_smooth w hx)]
    exact (dirDeriv_congr w (h.mono fun _ hy => dirDeriv_swap w v hy)).eq_of_nhds
  have he : Δ f =ᶠ[𝓝 x] (dirDeriv 1 (dirDeriv 1 f) + dirDeriv I (dirDeriv I f)) :=
    h.mono fun _ hy => laplace_eq_dirDeriv (hy.of_le (by simp))
  rw [laplace_eq_dirDeriv ((dirDeriv_smooth v hx).of_le (by simp)),
    (dirDeriv_congr v he).eq_of_nhds,hs,hs]
  change _ = fderiv ℝ (dirDeriv 1 (dirDeriv 1 f) + dirDeriv I (dirDeriv I f)) x v
  rw [fderiv_add ((dirDeriv_smooth 1 (dirDeriv_smooth 1 hx)).differentiableAt (by simp))
    ((dirDeriv_smooth I (dirDeriv_smooth I hx)).differentiableAt (by simp))]
  rfl

/-- The two coordinate derivatives recover the full derivative as a smooth function. -/
theorem contDiffAt_of_dirDeriv {n : ℕ}
    (hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    (h₁ : ContDiffAt ℝ n (dirDeriv 1 f) x)
    (h₂ : ContDiffAt ℝ n (dirDeriv I f) x) :
    ContDiffAt ℝ (n+1 : ℕ) f x := by
  rw [Nat.cast_add,Nat.cast_one,contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fderiv ℝ f,⟨_,hd,fun _ hy => hy.hasFDerivAt⟩,?_⟩
  let B := ContinuousLinearMap.smulRightL ℝ ℂ E
  have hd₁ := (B Complex.reCLM).contDiff.contDiffAt.comp x h₁
  have hd₂ := (B Complex.imCLM).contDiff.contDiffAt.comp x h₂
  refine (hd₁.add hd₂).congr_of_eventuallyEq ?_
  filter_upwards with z
  ext w
  change fderiv ℝ f z w = w.re • fderiv ℝ f z 1 + w.im • fderiv ℝ f z I
  rw [← map_smul,← map_smul,← map_add]
  simp [Complex.real_smul]


end Planar
end NonlinearBKNMorphism.Examples.HiggsCurve.Bundle

