import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-! # Differentiation of families in the uniform norm on a compact set -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace NonlinearBKNMorphism.ProjectiveMonodromy

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A continuous family of differentials can be evaluated on one fixed vector
to obtain a continuous function on the compact parameter space. -/
private def uniformDerivative {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (D : C(X, ℂ →L[ℝ] A)) : ℂ →L[ℝ] C(X,A) :=
  LinearMap.mkContinuous
    { toFun := fun z => ⟨fun x => D x z, D.continuous.clm_apply continuous_const⟩
      map_add' := fun z w => by
        ext x
        exact map_add (D x) z w
      map_smul' := fun r z => by
        ext x
        exact map_smul (D x) r z } ‖D‖ (fun z => by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg D) (norm_nonneg z))]
      intro x
      exact ((D x).le_opNorm z).trans (mul_le_mul_of_nonneg_right
        (D.norm_coe_le_norm x) (norm_nonneg _)))

/-- Joint continuity of the pointwise derivatives gives one radius for the
mean value inequality, uniformly in the compact parameter. -/
private theorem uniform_hasFDerivAt {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (G : ℂ → C(X,A)) (D : ℂ → C(X, ℂ →L[ℝ] A))
    (hD : Continuous D)
    (h : ∀ t x, HasFDerivAt (fun s => G s x) (D t x) t) (t : ℂ) :
    HasFDerivAt G (uniformDerivative (D t)) t := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := (Metric.continuousAt_iff (f := D) (a := t)).mp hD.continuousAt ε hε
  filter_upwards [ball_mem_nhds t hδ] with s hs
  rw [ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (s - t)))]
  intro x
  change ‖G s x - G t x - D t x (s - t)‖ ≤ ε * ‖s - t‖
  apply (convex_ball t δ).norm_image_sub_le_of_norm_fderiv_le'
    (f := fun u => G u x) (𝕜 := ℝ) (fun u _ => (h u x).differentiableAt)
    _ (mem_ball_self hδ) hs
  intro u hu
  rw [(h u x).fderiv]
  exact ((D u - D t).norm_coe_le_norm x).trans
    (by rw [← dist_eq_norm]; exact (hd hu).le)

variable (K : Set E) (g : ℂ → E → A)
    (h : ∀ t, ∀ x ∈ K, ContDiffAt ℝ 1 (Function.uncurry g) (t,x))

/-- Restrict the second argument to the chosen set. -/
def compactFamily (t : ℂ) : C(↥K,A) where
  toFun x := g t x.val
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (h t x.val x.property).continuousAt.comp (f := fun y : K => (t,y.val))
      ((show ContinuousAt (fun _ : K => t) x from continuousAt_const).prodMk
        (continuous_subtype_val.continuousAt (x := x)))

@[simp] theorem compactFamily_apply (t : ℂ) (x : K) :
    compactFamily K g h t x = g t x.val := rfl

private def compactFamilyD (t : ℂ) : C(↥K, ℂ →L[ℝ] A) where
  toFun x := (fderiv ℝ (Function.uncurry g) (t,x.val)).comp (ContinuousLinearMap.inl ℝ ℂ E)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (((h t x.val x.property).continuousAt_fderiv one_ne_zero).comp
      (f := fun y : K => (t,y.val)) ((show ContinuousAt (fun _ : K => t) x from continuousAt_const).prodMk
        (continuous_subtype_val.continuousAt (x := x)))).clm_comp
        continuousAt_const

private theorem compactFamilyD_continuous : Continuous (compactFamilyD K g h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  rw [continuous_iff_continuousAt]
  intro p
  exact (((h p.1 p.2.val p.2.property).continuousAt_fderiv one_ne_zero).comp
    (f := fun y : ℂ × K => (y.1, y.2.val)) (continuousAt_fst.prodMk (continuous_subtype_val.continuousAt.comp continuousAt_snd))).clm_comp
      continuousAt_const

private theorem compactFamilyD_hasFDerivAt (t : ℂ) (x : K) :
    HasFDerivAt (fun s => g s x.val) (compactFamilyD K g h t x) t :=
  ((h t x.val x.property).differentiableAt one_ne_zero).hasFDerivAt.comp t
    (f := fun s => (s,x.val)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x.val)

variable [CompactSpace K]

/-- A jointly real C¹ family is differentiable into the uniform norm on any
compact set of the second variable. -/
theorem compactFamily_differentiableAt (t : ℂ) :
    DifferentiableAt ℝ (compactFamily K g h) t :=
  (uniform_hasFDerivAt (compactFamily K g h) _ (compactFamilyD_continuous K g h)
    (compactFamilyD_hasFDerivAt K g h) t).differentiableAt

/-- Evaluation commutes with the real Fréchet derivative of the family. -/
theorem compactFamily_fderiv (t z : ℂ) (x : K) :
    fderiv ℝ (compactFamily K g h) t z x = fderiv ℝ (fun s => g s x.val) t z := by
  rw [(uniform_hasFDerivAt (compactFamily K g h) _ (compactFamilyD_continuous K g h)
    (compactFamilyD_hasFDerivAt K g h) t).fderiv, (compactFamilyD_hasFDerivAt K g h t x).fderiv]
  rfl

end NonlinearBKNMorphism.ProjectiveMonodromy
