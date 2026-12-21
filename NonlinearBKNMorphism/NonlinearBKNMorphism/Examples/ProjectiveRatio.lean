import NonlinearBKNMorphism.Examples.ProjectiveAffineChart
import NonlinearBKNMorphism.Examples.ProjectiveHomogeneous

/-!
# Derivatives and curvature in affine coordinates

Normalizing the first homogeneous coordinate preserves the Chern form
because the derivative of the factor only contributes radial terms.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537.Affine

open scoped ContDiff Topology

variable {k : ℕ} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (e : Ambient k ≃ₗᵢ[ℂ] G)

theorem ratio_linear (w : G) (hw : index e w ≠ 0) (v : G) :
    fderiv ℝ (ratioCoord e) w (Complex.I • v) =
      Complex.I • fderiv ℝ (ratioCoord e) w v := by
  have h := (ratio_smooth e w hw).differentiableAt (by simp)
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (ratioCoord e) w) _ _

theorem ratio_deriv (w : G) (hw : index e w ≠ 0) :
    ∃ d : G →L[ℂ] ℂ, ∀ v,
      e (direction (fderiv ℝ (ratioCoord e) w v)) = (index e w)⁻¹ • v + d v • w := by
  let R := ratioCoord e
  let J := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (WithLp.linearEquiv 2 ℂ (ℂ × Model k)).symm.toContinuousLinearMap
  let a : G → ℂ := fun u => (index e u)⁻¹
  have ha : DifferentiableAt ℂ a w :=
    ((index_smooth e).contDiffAt.inv hw).differentiableAt (by simp)
  have hR : DifferentiableAt ℂ R w := (ratio_smooth e w hw).differentiableAt (by simp)
  have h₁ := J.hasFDerivAt.comp w ((hasFDerivAt_const (1 : ℂ) w).prodMk hR.hasFDerivAt)
  have h₂ := ha.hasFDerivAt.smul (hasFDerivAt_id w)
  have he : J ∘ (fun u => ((1 : ℂ),R u)) =ᶠ[𝓝 w] a • id := by
    filter_upwards [(index_smooth e).continuous.continuousAt.eventually_ne hw] with u hu
    exact ratio_lift e u hu
  have he' := h₁.unique (h₂.congr_of_eventuallyEq he)
  refine ⟨fderiv ℂ a w,fun v => ?_⟩
  rw [(hR.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact DFunLike.congr_fun he' v

theorem ratio_curvature {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (A : Gauge B G) {x : B} (h : DifferentiableAt ℝ A x) (w : G)
    (hw : index e w ≠ 0) (hn : w ≠ 0) (b c : B) (u v : G) :
    chernForm ((-1 : ℝ) • coefficient A) (x,e (representative (ratioCoord e w)))
      (b,e (direction (fderiv ℝ (ratioCoord e) w u)))
      (c,e (direction (fderiv ℝ (ratioCoord e) w v))) =
      chernForm ((-1 : ℝ) • coefficient A) (x,w) (b,u) (c,v) := by
  obtain ⟨d,hd⟩ := ratio_deriv e w hw
  rw [ratio_lift e w hw,hd,hd,chern_jet A h hn (inv_ne_zero hw)]

end NonlinearBKNMorphism.Subbundles.Projective537.Affine
