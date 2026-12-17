import ComplexFiberBundle.Cohomology.Dolbeault.SecondDolbeault

/-! # Naturality of the exterior Dolbeault derivative -/

noncomputable section
open Complex
open scoped ContDiff

namespace NonlinearHodge.PaperGeometry.LocalDolbeault

variable {E G F H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H] [IsScalarTower ℝ ℂ H]

theorem dbarOne_add {A B : E → E → F} {x : E}
    (hA : ∀ w, DifferentiableAt ℝ (fun z => A z w) x)
    (hB : ∀ w, DifferentiableAt ℝ (fun z => B z w) x) (u v : E) :
    dbarOne (fun z w => A z w + B z w) x u v = dbarOne A x u v + dbarOne B x u v := by
  unfold dbarOne
  have H (w t : E) : dbar (fun z => A z w + B z w) x t =
      dbar (fun z => A z w) x t + dbar (fun z => B z w) x t := dbar_add (hA w) (hB w) t
  rw [H, H]
  abel

theorem dbarOne_const_smul {A : E → E → F} {x : E}
    (hA : ∀ w, DifferentiableAt ℝ (fun z => A z w) x) (c : ℂ) (u v : E) :
    dbarOne (fun z w => c • A z w) x u v = c • dbarOne A x u v := by
  unfold dbarOne
  have H (w t : E) : dbar (fun z => c • A z w) x t = c • dbar (fun z => A z w) x t :=
    dbar_const_smul (hA w) c t
  rw [H, H, smul_sub]

theorem smooth_dbarOne {A : E → E → F} {x : E}
    (hA : ∀ w, ContDiffAt ℝ ∞ (fun z => A z w) x) (u v : E) :
    ContDiffAt ℝ ∞ (fun z => dbarOne A z u v) x := by
  have h (w t : E) : ContDiffAt ℝ ∞ (fun z => dbar (fun z' => A z' w) z t) x := by
    have hj := (hA w).fderiv_right (m := ∞) (by simp)
    exact ((hj.clm_apply (contDiffAt_const (c := t))).add
      ((hj.clm_apply (contDiffAt_const (c := I • t))).const_smul I)).const_smul ((2 : ℂ)⁻¹)
  exact (h v u).sub (h u v)

/-- Transformation of the coefficient frame. -/
theorem dbarOne_frame {A : E → E → F} {T : E → F →L[ℂ] H} {x : E}
    (hT : DifferentiableAt ℂ T x) (hA : ∀ w, DifferentiableAt ℝ (fun z => A z w) x) (u v : E) :
    dbarOne (fun z w => T z (A z w)) x u v = T x (dbarOne A x u v) := by
  unfold dbarOne
  rw [dbar_frame hT (hA v), dbar_frame hT (hA u), map_sub]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
/-- The derivative of a one-form applied to the derivative of a map. The
second term differentiates the moving vector argument. -/
private theorem derivative_pullback_eval {g : E → G} {A : G → G →L[ℝ] F} {x : E}
    (hg : DifferentiableAt ℂ g x) (hJ : DifferentiableAt ℂ (fderiv ℂ g) x)
    (hA : DifferentiableAt ℝ A (g x)) (u v : E) :
    fderiv ℝ (fun z => A (g z) (fderiv ℂ g z v)) x u =
      fderiv ℝ (fun y => A y (fderiv ℂ g x v)) (g x) (fderiv ℂ g x u) +
        A (g x) (fderiv ℂ (fderiv ℂ g) x u v) := by
  let J := fderiv ℂ g
  have hg' := hg.hasFDerivAt.restrictScalars ℝ
  have hJ' := ((ContinuousLinearMap.apply ℂ G v).hasFDerivAt.comp x hJ.hasFDerivAt).restrictScalars ℝ
  have h := (hA.hasFDerivAt.comp x hg').clm_apply hJ'
  have ev := (ContinuousLinearMap.apply ℝ F (J x v)).hasFDerivAt.comp (g x) hA.hasFDerivAt
  calc
    _ = A (g x) (fderiv ℂ J x u v) + fderiv ℝ A (g x) (J x u) (J x v) :=
      DFunLike.congr_fun h.fderiv u
    _ = _ := by
      rw [add_comm]
      exact congrArg (· + A (g x) (fderiv ℂ J x u v)) (DFunLike.congr_fun ev.fderiv (J x u)).symm

theorem dbarOne_pullback {g : E → G} {A : G → G →L[ℝ] F} {x : E}
    (hg : ContDiffAt ℂ 2 g x) (hA : DifferentiableAt ℝ A (g x)) (u v : E) :
    dbarOne (fun z w => A (g z) (fderiv ℂ g z w)) x u v =
      dbarOne (fun y w => A y w) (g x) (fderiv ℂ g x u) (fderiv ℂ g x v) := by
  have h := hg.differentiableAt (by norm_num)
  have hj := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hs := hg.isSymmSndFDerivAt (by simp)
  simp only [dbarOne, dbar, antiPart_apply, derivative_pullback_eval h hj hA,
    map_smul, smul_add, ContinuousLinearMap.smul_apply]
  rw [hs.eq v u]
  abel

/-- A one-form and its transformed coefficient give the same exterior
derivative in two holomorphic coordinate systems. -/
theorem dbarOne_covariant {g : E → G} {A : E → E →L[ℝ] F} {B : G → G →L[ℝ] H}
    {T : E → F →L[ℂ] H} {x : E}
    (hg : ContDiffAt ℂ 2 g x) (hB : DifferentiableAt ℝ B (g x))
    (hA : DifferentiableAt ℝ A x) (hT : DifferentiableAt ℂ T x)
    (h : ∀ w, (fun z => B (g z) (fderiv ℂ g z w)) =ᶠ[nhds x] fun z => T z (A z w))
    (u v : E) :
    dbarOne (fun y w => B y w) (g x) (fderiv ℂ g x u) (fderiv ℂ g x v) =
      T x (dbarOne (fun z w => A z w) x u v) := by
  rw [← dbarOne_pullback hg hB]
  exact (dbarOne_congr_germ h u v).trans (dbarOne_frame hT
    (fun w => (ContinuousLinearMap.apply ℝ F w).differentiableAt.comp x hA) u v)

end NonlinearHodge.PaperGeometry.LocalDolbeault
