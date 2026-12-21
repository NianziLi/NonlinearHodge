import NonlinearBKNMorphism.Examples.Projective537Vertical

/-!
# §5.37 – radial invariance of the projective Chern form

The product of the connection coefficient with the squared norm is a
differentiable numerator. Differentiating this identity shows that contraction
of the curvature with any complex multiple of the representative vanishes.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537

open scoped InnerProductSpace

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (A : Gauge B E) {x : B} {z : E}

private theorem coefficient_numerator (y v : B × E) :
    ⟪y.2, y.2⟫_ℂ * coefficient A y ![v] = ⟪y.2, v.2 + A y.1 v.1 y.2⟫_ℂ := by
  rw [coefficient_eval, inner_self_eq_norm_sq_to_K, Complex.real_smul]
  change (‖y.2‖ : ℂ) ^ 2 * (↑((‖y.2‖ ^ 2)⁻¹ : ℝ) * _) = _
  by_cases hy : y.2 = 0
  · simp [hy]
  rw [Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc, mul_inv_cancel₀, one_mul]
  · rfl
  · exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))

private theorem weighted_derivative (h : DifferentiableAt ℝ A x) (hz : z ≠ 0)
    (u v : B × E) :
    ⟪z,z⟫_ℂ * fderiv ℝ (fun y => coefficient A y ![v]) (x,z) u =
      ⟪z, A x v.1 u.2 + fderiv ℝ A x u.1 v.1 z⟫_ℂ + ⟪u.2, v.2 + A x v.1 z⟫_ℂ -
      coefficient A (x,z) ![v] * (⟪z,u.2⟫_ℂ + ⟪u.2,z⟫_ℂ) := by
  let p := (x,z)
  let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hs : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ B E) p := hasFDerivAt_snd
  have ha : DifferentiableAt ℝ A (Prod.fst p) := h
  have hf := ((ha.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) v.1 p))
  have hp := ((R.hasFDerivAt.comp p hf).clm_apply hs).const_add v.2
  have hc := (differentiable_coefficient A h hz).hasFDerivAt.continuousAlternatingMap_apply_const ![v]
  have hd := (hs.inner ℂ hs).fun_mul hc.differentiableAt.hasFDerivAt
  have he := hd.unique ((hs.inner ℂ hp).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => coefficient_numerator A y v))
  have hu := DFunLike.congr_fun he u
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.flip_apply] at hu
  change ⟪z,z⟫_ℂ * fderiv ℝ (fun y => coefficient A y ![v]) (x,z) u +
      coefficient A (x,z) ![v] * (⟪z,u.2⟫_ℂ + ⟪u.2,z⟫_ℂ) =
      ⟪z, A x v.1 u.2 + (A x 0 + fderiv ℝ A x u.1 v.1) z⟫_ℂ +
        ⟪u.2, v.2 + A x v.1 z⟫_ℂ at hu
  apply eq_sub_of_add_eq
  simpa using hu

/-- The full complex curvature kills the tangent to the scalar orbit. -/
theorem extDeriv_radial (h : DifferentiableAt ℝ A x) (hz : z ≠ 0)
    (u : B × E) (a : ℂ) :
    extDeriv (coefficient A) (x,z) ![u,(0,a • z)] = 0 := by
  have hn : ⟪z,z⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hz
  have hc : coefficient A (x,z) ![(0,a • z)] = a := by
    apply mul_left_cancel₀ hn
    refine (coefficient_numerator A (x,z) (0,a • z)).trans ?_
    simp [inner_smul_right, mul_comm]
  have he : extDeriv (coefficient A) (x,z) ![u,(0,a • z)] =
      fderiv ℝ (fun y => coefficient A y ![(0,a • z)]) (x,z) u -
      fderiv ℝ (fun y => coefficient A y ![u]) (x,z) (0,a • z) := by
    rw [extDeriv_apply (differentiable_coefficient A h hz), Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]
    rfl
  have hu := coefficient_numerator A (x,z) u
  dsimp only at hu
  rw [he]
  apply mul_left_cancel₀ hn
  rw [mul_sub, weighted_derivative A h hz, weighted_derivative A h hz, hc, mul_zero]
  simp only [map_zero, zero_apply, add_zero, zero_add, inner_zero_right,
    map_smul, inner_smul_right, inner_smul_left]
  rw [← hu]
  rw [inner_add_right] at hu
  linear_combination a * hu

/-- The Chern form depends only on the classes of the two tangent lifts
modulo the complex line through the nonzero representative. -/
theorem chern_radial (h : DifferentiableAt ℝ A x) (hz : z ≠ 0)
    (u v : B × E) (a b : ℂ) :
    chernForm ((-1 : ℝ) • coefficient A) (x,z) (u - (0,a • z)) (v - (0,b • z)) =
      chernForm ((-1 : ℝ) • coefficient A) (x,z) u v := by
  let C := extDeriv (coefficient A) (x,z)
  have sub (p q : B × E) (r : ℂ) : C ![p,q - (0,r • z)] = C ![p,q] := by
    have e (t : B × E) : Function.update ![p,q] (1 : Fin 2) t = ![p,t] := by
      funext i
      fin_cases i <;> simp
    have he := C.map_update_sub ![p,q] 1 q (0,r • z)
    rw [e,e,e, show C ![p,(0,r • z)] = 0 from extDeriv_radial A h hz p r, sub_zero] at he
    exact he
  have sw (p q : B × E) : C ![p,q] = -C ![q,p] := by
    have e : ![p,q] = ![q,p] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact C.toAlternatingMap.map_swap _ (by decide : (0 : Fin 2) ≠ 1)
  have he : C ![u - (0,a • z), v - (0,b • z)] = C ![u,v] := by
    rw [sub, sw, sub, ← sw]
  dsimp [C] at he
  simp only [chernForm, extDeriv_smul, neg_smul, one_smul, ContinuousAlternatingMap.neg_apply, he]

end NonlinearBKNMorphism.Subbundles.Projective537
