import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Strict descent along a segment

The one-dimensional mean value theorem is applied first to the
directional derivative and then to the original function.
-/

namespace NonlinearBKNMorphism.ProjectiveMonodromy
open Set

private theorem descent_of_deriv_neg {F G : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (h : ∀ s ∈ Icc (0 : ℝ) r, HasDerivAt F (G s) s)
    (hneg : ∀ s ∈ Ioo (0 : ℝ) r, G s < 0) : F r < F 0 := by
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope F G hr
    (fun y hy => (h y hy).continuousAt.continuousWithinAt)
    (fun y hy => h y (Ioo_subset_Icc_self hy))
  have hlt := hneg s hs
  rw [he,sub_zero,div_lt_iff₀ hr,zero_mul] at hlt
  exact sub_neg.mp hlt

/-- Negative second directional derivative and a nonpositive first
derivative at the initial point imply strict descent along the ray. -/
theorem line_descent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {a u : X} {r : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Icc (0 : ℝ) r, ContDiffAt ℝ 2 f (a + t • u))
    (h₂ : ∀ t ∈ Icc (0 : ℝ) r, fderiv ℝ (fderiv ℝ f) (a + t • u) u u < 0)
    (h₁ : fderiv ℝ f a u ≤ 0) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) r) :
    f (a + t • u) < f a := by
  let γ := fun s : ℝ => a + s • u
  let F := f ∘ γ
  let G := fun s => fderiv ℝ f (γ s) u
  let H := fun s => fderiv ℝ (fderiv ℝ f) (γ s) u u
  have hγ (s : ℝ) : HasDerivAt γ u s := by
    apply (hasDerivAt_const_add_iff a).mpr
    simpa using (hasDerivAt_id' s).smul_const u
  have hF (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) : HasDerivAt F (G s) s :=
    ((hf s hs).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hG (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) : HasDerivAt G (H s) s := by
    have hd := ((hf s hs).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    have he : HasFDerivAt (fun x => fderiv ℝ f x u)
        ((fderiv ℝ (fderiv ℝ f) (γ s)).flip u) (γ s) := by
      simpa [γ] using hd.hasFDerivAt.clm_apply (hasFDerivAt_const u (γ s) (𝕜 := ℝ))
    exact he.comp_hasDerivAt s (hγ s)
  have hneg (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) r) : G s < 0 := by
    have hsub : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) r := Icc_subset_Icc_right hs.2.le
    have hlt := descent_of_deriv_neg (G := H) hs.1 (fun y hy => hG y (hsub hy))
      (fun y hy => h₂ y (hsub (Ioo_subset_Icc_self hy)))
    exact hlt.trans_le (by simpa [G,γ] using h₁)
  have hft : F (min t r) < F 0 :=
    descent_of_deriv_neg (lt_min ht.1 hr)
      (fun s hs => hF s ⟨hs.1,hs.2.trans (min_le_right _ _)⟩)
      (fun s hs => hneg s ⟨hs.1,hs.2.trans_le (min_le_right _ _)⟩)
  simpa [F,γ,min_eq_left ht.2] using hft

end NonlinearBKNMorphism.ProjectiveMonodromy
