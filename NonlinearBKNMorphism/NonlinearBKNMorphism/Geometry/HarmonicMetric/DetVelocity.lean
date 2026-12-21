import NonlinearBKNMorphism.Geometry.HarmonicMetric.DeterminantMetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Infinitesimal change of determinant metric

Compare a moving Gram matrix to the pullback by 1 - tK. Equality of
the entries and their first derivatives at zero suffices. The auxiliary
linear map only needs to be invertible near zero.
-/

noncomputable section
namespace NonlinearBKNMorphism.HarmonicMetric.DetMetric

open Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]

/-- Complex differential of the determinant at the identity. -/
def detD (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : (E →L[ℂ] E) →L[ℂ] ℂ :=
  fderiv ℂ (fun L : E →L[ℂ] E => LinearMap.det L.toLinearMap) (ContinuousLinearMap.id ℂ E)

theorem differentiable_det :
    Differentiable ℂ (fun L : E →L[ℂ] E => LinearMap.det L.toLinearMap) := by
  let b := Module.finBasis ℂ E
  have hc (i j) : Differentiable ℂ (fun L : E →L[ℂ] E => b.repr (L (b j)) i) :=
    (b.coord i).toContinuousLinearMap.differentiable.comp
      (ContinuousLinearMap.apply ℂ E (b j)).differentiable
  simp only [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe]
  fun_prop

private def test (K : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E - t • K

omit [FiniteDimensional ℂ E] in
private theorem test_zero (K : E →L[ℂ] E) : test K 0 = ContinuousLinearMap.id ℂ E := by
  simp [test]

omit [FiniteDimensional ℂ E] in
private theorem det_test_zero (K : E →L[ℂ] E) :
    LinearMap.det (test K 0).toLinearMap = 1 := by
  rw [test_zero]
  exact LinearMap.det_id

private theorem det_test_derivative (K : E →L[ℂ] E) :
    HasDerivAt (fun t => LinearMap.det (test K t).toLinearMap) (-(detD E K)) 0 := by
  have ht : HasDerivAt (test K) (-K) 0 := by
    simpa only [one_smul, test] using!
      (((hasDerivAt_id' (0 : ℝ)).smul_const K).const_sub (ContinuousLinearMap.id ℂ E))
  have hd := ((differentiable_det (ContinuousLinearMap.id ℂ E)).hasFDerivAt.restrictScalars ℝ)
  have e := hd.comp_hasDerivAt_of_eq 0 ht (test_zero K).symm
  rw [map_neg] at e
  exact e

private def arrayWeight {n : ℕ} (M : Fin n → Fin n → ℂ) : ℝ :=
  (Matrix.of M).det.re

private theorem array_differentiable {n : ℕ} :
    Differentiable ℝ (arrayWeight (n := n)) := by
  have hd : Differentiable ℝ (fun M : Fin n → Fin n → ℂ => (Matrix.of M).det) := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    fun_prop
  exact Complex.reCLM.differentiable.comp hd

private def array (h : E → E → ℂ) :
    Fin (Module.finrank ℂ E) → Fin (Module.finrank ℂ E) → ℂ :=
  fun i j => h (Module.finBasis ℂ E i) (Module.finBasis ℂ E j)

private theorem weight_first_order {h g : ℝ → E → E → ℂ} {v : E → E → ℂ}
    (he : h 0 = g 0)
    (hh : ∀ a b, HasDerivAt (fun t => h t a b) (v a b) 0)
    (hg : ∀ a b, HasDerivAt (fun t => g t a b) (v a b) 0)
    {d : ℝ} (hd : HasDerivAt (fun t => weight (g t)) d 0) :
    HasDerivAt (fun t => weight (h t)) d 0 := by
  have h₁ : HasDerivAt (fun t => array (h t)) (array v) 0 :=
    hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mpr fun _ => hh _ _
  have h₂ : HasDerivAt (fun t => array (g t)) (array v) 0 :=
    hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mpr fun _ => hg _ _
  have hw := (array_differentiable (array (g 0))).hasFDerivAt
  have hw₁ := hw.comp_hasDerivAt_of_eq 0 h₁ (congrArg array he.symm)
  have hw₂ := hw.comp_hasDerivAt 0 h₂
  rw [hd.unique hw₂]
  exact hw₁

private def transform (H : Form E) (L : E ≃ₗ[ℂ] E) : Form E where
  form := LinearMap.mk₂ ℝ (fun a b => H.form (L a) (L b))
    (by intros; simp)
    (by
      intro c a b
      have he : L (c • a) = c • L a := (L.restrictScalars ℝ).map_smul c a
      simp [he])
    (by intros; simp)
    (by
      intro c a b
      have he : L (c • b) = c • L b := (L.restrictScalars ℝ).map_smul c b
      simp [he])
  linear_I a b := by
    change H.form (L a) (L (Complex.I • b)) = Complex.I * H.form (L a) (L b)
    rw [map_smul]
    exact H.linear_I _ _
  symm a b := H.symm _ _
  pos a ha := H.pos _ ((map_ne_zero_iff L L.injective).mpr ha)

private def moving (H : Form E) (K : E →L[ℂ] E) (t : ℝ) (a b : E) : ℂ :=
  H.form (test K t a) (test K t b)

omit [FiniteDimensional ℂ E] in
private theorem moving_derivative (H : Form E) (K : E →L[ℂ] E) (a b : E) :
    HasDerivAt (fun t => moving H K t a b) (-H.form (K a) b - H.form a (K b)) 0 := by
  have e (t : ℝ) : moving H K t a b =
      H.form a b - t • H.form (K a) b - t • H.form a (K b) + (t*t) • H.form (K a) (K b) := by
    change H.form (a - t • K a) (b - t • K b) = _
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_sub, smul_smul]
    abel
  simp_rw [e]
  have ht := hasDerivAt_id' (0 : ℝ)
  simpa using! ((((ht.smul_const (H.form (K a) b)).const_sub (H.form a b)).sub
    (ht.smul_const (H.form a (K b)))).add ((ht.mul ht).smul_const (H.form (K a) (K b))))

private theorem moving_weight (H : Form E) (K : E →L[ℂ] E) :
    (fun t => weight (moving H K t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => weight (fun a b => H.form a b) * ‖LinearMap.det (test K t).toLinearMap‖^2) := by
  filter_upwards [(det_test_derivative K).continuousAt.eventually_ne
    (show LinearMap.det (test K 0).toLinearMap ≠ 0 by rw [det_test_zero]; exact one_ne_zero)]
    with t ht
  have hi : IsUnit (LinearMap.det (test K t).toLinearMap) := isUnit_iff_ne_zero.mpr ht
  let L := LinearMap.equivOfIsUnitDet hi
  have hw := weight_change H (transform H L) L (fun _ _ => rfl)
  have hel : L.toLinearMap = (test K t).toLinearMap := LinearMap.coe_equivOfIsUnitDet hi
  have hform : (fun a b => (transform H L).form a b) = moving H K t := by
    funext a b
    change H.form (L.toLinearMap a) (L.toLinearMap b) = _
    rw [hel]
    rfl
  rw [hform, hel] at hw
  exact hw

theorem log_velocity (H : Form E) (K : E →L[ℂ] E) {h : ℝ → E → E → ℂ}
    (he : ∀ a b, h 0 a b = H.form a b)
    (hd : ∀ a b, HasDerivAt (fun t => h t a b) (-H.form (K a) b - H.form a (K b)) 0) :
    HasDerivAt (fun t => Real.log (weight (h t))) (-2 * ((detD E) K).re) 0 := by
  have ha := (det_test_derivative K).norm_sq
  rw [det_test_zero] at ha
  have hi : inner ℝ (1 : ℂ) (-detD E K) = -(detD E K).re := by
    rw [inner_neg_right]
    simp
  rw [hi] at ha
  have hb := (ha.const_mul (weight (fun a b => H.form a b))).congr_of_eventuallyEq
    (moving_weight H K)
  have e : h 0 = moving H K 0 := by
    funext a b
    rw [he, moving, test_zero]
    rfl
  have ht := weight_first_order (v := fun a b => -H.form (K a) b - H.form a (K b))
    e hd (moving_derivative H K) hb
  have hw : weight (h 0) = weight (fun a b => H.form a b) := by
    rw [show h 0 = _ from funext (fun a => funext (he a))]
  have hp : 0 < weight (h 0) := hw.symm ▸ weight_pos H
  have hf := ht.log hp.ne'
  rw [hw] at hf
  convert hf using 1
  have hpos := weight_pos H
  field_simp

end NonlinearBKNMorphism.HarmonicMetric.DetMetric
