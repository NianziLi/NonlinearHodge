import NonlinearBKNMorphism.Analysis.ChernLu.IsometricCurvature
import Batteries.Tactic.OpenPrivate

/-!
# Cartan coordinates and normal holomorphic frames

Flat first derivatives of all pairings force a holomorphic family of
columns to have zero first derivative in a normal frame. This removes
the column term from the Levi form. The real parameter map can be
nonholomorphic since the scalar function is critical at the center.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex
open scoped InnerProductSpace

open private second_comp imag_dir from NonlinearBKNMorphism.Analysis.ChernLu.NormalMetric
open private Isometry.plane_eq from NonlinearBKNMorphism.Analysis.ChernLu.IsometricCurvature

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem cartan_second_neg (f : B → ℝ) (x X : B) :
    second f x (-X) = second f x X := by
  have he : dir f (-X) = -(dir f X) := funext fun y => map_neg (fderiv ℝ f y) X
  rw [second,he,dir,fderiv_neg,neg_apply,map_neg,neg_neg]
  rfl

private def cartanGram (U : B ≃L[ℂ] V) (G : V → V →L[ℝ] V) (a : V → B → V)
    (v w : V) (z : B) : ℂ := ⟪G (U z) (a v z), a w z⟫_ℂ

variable (U : B ≃L[ℂ] V) {G : V → V →L[ℝ] V} {x : B} {a : V → B → V} {F : V → B}
    (hG : NormalAt G (U x)) (ha : ∀ v, ContDiffAt ℂ 2 (a v) x)
    (ha₀ : ∀ v, a v x = v) (hF : ContDiffAt ℝ 2 F 0) (hF₀ : F 0 = x)
    (hD : ∀ u, fderiv ℝ F 0 u = -U.symm u)
    (hgram : ∀ v w, fderiv ℝ (fun z => ⟪G (U (F z)) (a v (F z)), a w (F z)⟫_ℂ) 0 = 0)

include hG ha

private theorem cartanGram_smooth (v w : V) : ContDiffAt ℝ 2 (cartanGram U G a v w) x := by
  have hu : ContDiffAt ℂ 2 U x := U.contDiff.contDiffAt
  exact ((hG.smooth.comp x (hu.restrict_scalars ℝ)).clm_apply
    ((ha v).restrict_scalars ℝ)).inner ℂ ((ha w).restrict_scalars ℝ)

include hF hF₀ hD hgram

private theorem cartanGram_flat (v w : V) : fderiv ℝ (cartanGram U G a v w) x = 0 := by
  have hd : ContDiffAt ℝ 2 (cartanGram U G a v w) (F 0) := by
    rw [hF₀]
    exact cartanGram_smooth U hG ha v w
  have hg := hgram v w
  change fderiv ℝ (cartanGram U G a v w ∘ F) 0 = 0 at hg
  rw [fderiv_comp _ (hd.differentiableAt (by norm_num))
    (hF.differentiableAt (by norm_num))] at hg
  apply ContinuousLinearMap.ext
  intro X
  have he := DFunLike.congr_fun hg (-(U X))
  rw [ContinuousLinearMap.comp_apply,hD,map_neg U.symm,neg_neg,U.symm_apply_apply,hF₀] at he
  exact he

include ha₀

private theorem cartanGram_dir (v w : V) (X : B) :
    ⟪v,dir (a w) X x⟫_ℂ + ⟪dir (a v) X x,w⟫_ℂ = 0 := by
  let A := G ∘ U
  have hu : DifferentiableAt ℝ U x := U.differentiableAt.restrictScalars ℝ
  have hd := hG.smooth.differentiableAt (by norm_num)
  have hA : DifferentiableAt ℝ A x := hd.comp x hu
  have hA₀ : fderiv ℝ A x = 0 := by
    unfold A
    rw [fderiv_comp _ hd hu,hG.flat,ContinuousLinearMap.zero_comp]
  have h (u : V) := ((ha u).restrict_scalars ℝ).differentiableAt (by norm_num)
  have he := DFunLike.congr_fun (cartanGram_flat U hG ha hF hF₀ hD hgram v w) X
  change fderiv ℝ (fun y => ⟪A y (a v y),a w y⟫_ℂ) x X = 0 at he
  rw [fderiv_inner_apply ℂ (hA.clm_apply (h v)) (h w),
    fderiv_clm_apply hA (h v),hA₀] at he
  simpa only [dir,A,Function.comp_apply,hG.value,ha₀,_root_.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,_root_.zero_apply,
    ContinuousLinearMap.id_apply,add_zero] using he

/-- Vanishing of the first derivative of the columns follows from the
pairings in real directions and their rotations by the complex structure. -/
theorem cartanColumn_flat (v : V) (X : B) : dir (a v) X x = 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [inner_zero_right]
  have hg := cartanGram_dir U hG ha ha₀ hF hF₀ hD hgram w v
  have hr := hg X
  have hi := hg (I • X)
  rw [imag_dir ((ha v).differentiableAt (by norm_num)),
    imag_dir ((ha w).differentiableAt (by norm_num)),inner_smul_right,inner_smul_left,
    conj_I,neg_mul,← sub_eq_add_neg,← mul_sub] at hi
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left I_ne_zero)
  rw [← hh,← two_mul] at hr
  exact (mul_eq_zero.mp hr).resolve_left two_ne_zero

/-- The two real second derivatives along a complex line in Cartan
coordinates recover the signed curvature term of the normal frame. -/
theorem cartanPlane (v : V) :
    let h := fun z => (⟪G (U (F z)) (a v (F z)),a v (F z)⟫_ℂ).re
    (second h 0 v + second h 0 (I • v)) / 2 = fiberTerm G (U x) v v := by
  let H := reCLM ∘ cartanGram U G a v v
  have hs := cartanGram_smooth U hG ha v v
  have hH : ContDiffAt ℝ 2 H (F 0) := by
    rw [hF₀]
    exact reCLM.contDiff.contDiffAt.comp x hs
  have hH₀ : fderiv ℝ H (F 0) = 0 := by
    unfold H
    rw [hF₀,fderiv_comp x reCLM.differentiableAt (hs.differentiableAt (by norm_num)),
      cartanGram_flat U hG ha hF hF₀ hD hgram v v,ContinuousLinearMap.comp_zero]
  have he (u : V) : second (H ∘ F) 0 u = second H x (U.symm u) := by
    rw [second_comp hH hF hH₀,hF₀,dir,hD,cartan_second_neg]
  have hp := Isometry.plane_eq (u := U) hG U.contDiff.contDiffAt (ha v) (U.symm v)
  dsimp only at hp
  have hv : U.toContinuousLinearMap (U.symm v) = v := U.apply_symm_apply v
  rw [cartanColumn_flat U hG ha ha₀ hF hF₀ hD hgram v,U.hasFDerivAt.fderiv,hv,ha₀,
    norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hp
  change (second (H ∘ F) 0 v + second (H ∘ F) 0 (I • v)) / 2 = _
  rw [he,he,map_smul]
  exact hp

end NonlinearBKNMorphism.ChernLu.Normal
