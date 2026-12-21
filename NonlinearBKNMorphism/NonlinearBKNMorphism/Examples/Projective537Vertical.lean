import NonlinearBKNMorphism.Examples.Projective537Degree

/-!
# §5.37 – the vertical Fubini–Study form and the induced horizontal distribution

We represent a tangent vector at a complex line by the unique lift at
a unit representative z in the orthogonal complement of z. The curvature
of the dual tautological line restricts to the usual Fubini–Study metric
on these vectors and pairs them trivially with horizontal lifts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537

open scoped LinearAlgebra.Projectivization InnerProductSpace

variable {B E F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (A : Gauge B E) {x : B} {z : E}

/-- Metric compatibility of the connection in a unitary frame. -/
def unitaryAt (x : B) : Prop :=
  ∀ (a : B) (v w : E), ⟪A x a v, w⟫_ℂ + ⟪v, A x a w⟫_ℂ = 0

theorem unitary_induced [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (j : F →ₗᵢ[ℂ] E) (hu : unitaryAt A x) : unitaryAt (induced A j) x := by
  intro a v w
  rw [induced_inner, ← inner_conj_symm (induced A j x a v) w,
    induced_inner, inner_conj_symm]
  exact hu a (j v) (j w)

private theorem coefficient_derivative (h : DifferentiableAt ℝ A x) (hz : z ≠ 0)
    (u v : B × E) (hv : ⟪z, v.2 + A x v.1 z⟫_ℂ = 0) :
    fderiv ℝ (fun y => coefficient A y ![v]) (x,z) u =
      (‖z‖^2)⁻¹ • (⟪z, A x v.1 u.2 + fderiv ℝ A x u.1 v.1 z⟫_ℂ +
        ⟪u.2, v.2 + A x v.1 z⟫_ℂ) := by
  let p := (x,z)
  let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hs : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ B E) p := hasFDerivAt_snd
  have ha : DifferentiableAt ℝ A (Prod.fst p) := h
  have hf := ((ha.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) v.1 p))
  have hp := ((R.hasFDerivAt.comp p hf).clm_apply hs).const_add v.2
  have hn := ((hs.differentiableAt.norm_sq ℂ).inv
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))).hasFDerivAt
  have hd := (hn.fun_smul (hs.inner ℂ hp)).fderiv
  simp only [coefficient_eval]
  refine (DFunLike.congr_fun hd u).trans ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.flip_apply]
  change (‖z‖ ^ 2)⁻¹ •
      (⟪z, A x v.1 u.2 + (A x 0 + fderiv ℝ A x u.1 v.1) z⟫_ℂ +
        ⟪u.2, v.2 + A x v.1 z⟫_ℂ) + _ • ⟪z, v.2 + A x v.1 z⟫_ℂ = _
  simp [hv]

private theorem exterior (h : DifferentiableAt ℝ A x) (hz : z ≠ 0)
    (u v : B × E) :
    extDeriv (coefficient A) (x,z) ![u,v] =
      fderiv ℝ (fun y => coefficient A y ![v]) (x,z) u -
      fderiv ℝ (fun y => coefficient A y ![u]) (x,z) v := by
  rw [extDeriv_apply (differentiable_coefficient A h hz), Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]
  rfl

/-- The mixed block vanishes for the horizontal lifts of a unitary connection. -/
theorem mixed_zero (h : DifferentiableAt ℝ A x) (hz : z ≠ 0)
    (hu : unitaryAt A x) (a : B) (v : E) (hv : ⟪z,v⟫_ℂ = 0) :
    chernForm ((-1 : ℝ) • coefficient A) (x,z) (lift A x z a) (0,v) = 0 := by
  have he : extDeriv (coefficient A) (x,z) ![lift A x z a,(0,v)] = 0 := by
    rw [exterior A h hz, coefficient_derivative A h hz _ _ (by simp [hv]),
      coefficient_derivative A h hz _ _ (by simp [lift])]
    simp [lift]
    rw [eq_neg_of_add_eq_zero_left (hu a z v)]
    simp
  simp [chernForm, extDeriv_smul, he]

/-- On the vertical tangent space the dual Chern form is the normalized
Fubini–Study form. The formula holds for any nonzero representative. -/
theorem vertical_fs (h : DifferentiableAt ℝ A x) (hz : z ≠ 0)
    (u v : E) (hu : ⟪z,u⟫_ℂ = 0) (hv : ⟪z,v⟫_ℂ = 0) :
    chernForm ((-1 : ℝ) • coefficient A) (x,z) (0,u) (0,v) =
      (⟪u,v⟫_ℂ).im / (Real.pi * ‖z‖^2) := by
  rw [chernForm, extDeriv_smul, neg_smul, one_smul, ContinuousAlternatingMap.neg_apply,
    Complex.neg_im, neg_neg, exterior A h hz,
    coefficient_derivative A h hz _ _ (by simp [hv]),
    coefficient_derivative A h hz _ _ (by simp [hu])]
  have he : ⟪v,u⟫_ℂ = (starRingEnd ℂ) ⟪u,v⟫_ℂ := (inner_conj_symm v u).symm
  simp only [map_zero, zero_apply, add_zero, inner_zero_right, zero_add,
    Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, he, Complex.conj_im]
  ring

theorem vertical_positive (h : DifferentiableAt ℝ A x) (hz : z ≠ 0)
    (u : E) (hu : ⟪z,u⟫_ℂ = 0) (hne : u ≠ 0) :
    0 < chernForm ((-1 : ℝ) • coefficient A) (x,z) (0,u) (0,Complex.I • u) := by
  rw [vertical_fs A h hz u _ hu (by rw [inner_smul_right, hu, mul_zero]),
    inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.I_mul_im]
  change 0 < ((‖u‖ : ℂ) ^ 2).re / (Real.pi * ‖z‖ ^ 2)
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact div_pos (pow_pos (norm_pos_iff.mpr hne) _)
    (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hz) _))

/-- Horizontal uniqueness after choosing the representative of a projective
tangent vector whose covariant derivative is perpendicular to the line. -/
theorem horizontal_unique (h : DifferentiableAt ℝ A x) (hz : z ≠ 0)
    (hu : unitaryAt A x) (u : B × E) (ho : ⟪z,u.2 + A x u.1 z⟫_ℂ = 0)
    (horth : ∀ v : E, ⟪z,v⟫_ℂ = 0 →
      chernForm ((-1 : ℝ) • coefficient A) (x,z) u (0,v) = 0) :
    u = lift A x z u.1 := by
  let w := u.2 + A x u.1 z
  have he : u = lift A x z u.1 + (0,w) := by
    ext <;> simp [lift, w]
  suffices hw : w = 0 by
    rw [hw] at he
    rwa [show ((0,0) : B × E) = 0 from rfl, add_zero] at he
  by_contra hn
  have hp := vertical_positive A h hz w ho hn
  have hi : ⟪z,Complex.I • w⟫_ℂ = 0 := by rw [inner_smul_right, show ⟪z,w⟫_ℂ = 0 from ho, mul_zero]
  have h₀ := mixed_zero A h hz hu u.1 _ hi
  have h₁ := horth _ hi
  let C := extDeriv ((-1 : ℝ) • coefficient A) (x,z)
  have hc : chernForm ((-1 : ℝ) • coefficient A) (x,z) u (0,Complex.I • w) =
      chernForm ((-1 : ℝ) • coefficient A) (x,z) (lift A x z u.1) (0,Complex.I • w) +
      chernForm ((-1 : ℝ) • coefficient A) (x,z) (0,w) (0,Complex.I • w) := by
    have hv : C ![u,(0,Complex.I • w)] =
        C ![lift A x z u.1,(0,Complex.I • w)] + C ![(0,w),(0,Complex.I • w)] := by
      have huv (q : B × E) :
          Function.update ![u,(0,Complex.I • w)] (0 : Fin 2) q = ![q,(0,Complex.I • w)] := by
        funext i
        fin_cases i <;> simp
      have hr := C.map_update_add ![u,(0,Complex.I • w)] (0 : Fin 2)
        (lift A x z u.1) (0,w)
      simp only [huv, ← he] at hr
      exact hr
    unfold chernForm
    dsimp [C] at hv
    rw [hv, Complex.add_im]
    ring
  rw [h₁, h₀, zero_add] at hc
  exact hp.ne hc

section Subbundle
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (j : F →ₗᵢ[ℂ] E)
    {w : F}

/-- Pullback of the full ambient Chern form, in all tangent directions. -/
theorem inclusion_pullback (h : DifferentiableAt ℝ A x) (hw : w ≠ 0)
    (u v : B × F) :
    chernForm ((-1 : ℝ) • coefficient A) (x,j w) (includeRep j u) (includeRep j v) =
      chernForm ((-1 : ℝ) • coefficient (induced A j)) (x,w) u v := by
  let J := includeRep (B := B) j
  have hv : j w ≠ 0 := (map_ne_zero_iff j j.injective).mpr hw
  have hd : DifferentiableAt ℝ (projectedConnection (pulled A) Prod.snd) (J (x,w)) :=
    differentiable_coefficient A h hv
  have he := chern_pullback (pulled A) Prod.snd J (x := (x,w)) contDiffAt_snd
    J.contDiff.contDiffAt hd u v
  rw [J.fderiv, induced_connection] at he
  unfold coefficient
  unfold chernForm at he ⊢
  simp only [extDeriv_smul, neg_smul, one_smul, ContinuousAlternatingMap.neg_apply,
    Complex.neg_im, neg_div, neg_neg] at he ⊢
  exact he

/-- The induced horizontal lift is orthogonal for the actual pulled-back
ambient dual curvature, even if the ambient connection does not preserve F. -/
theorem inclusion_mixed_zero (h : DifferentiableAt ℝ A x) (hw : w ≠ 0)
    (hu : unitaryAt A x) (a : B) (v : F) (hv : ⟪w,v⟫_ℂ = 0) :
    chernForm ((-1 : ℝ) • coefficient A) (x,j w)
      (includeRep j (lift (induced A j) x w a)) (0,j v) = 0 := by
  exact (inclusion_pullback A j h hw _ (0,v)).trans
    (mixed_zero _ (induced_differentiable A j h) hw (unitary_induced A j hu) a v hv)

/-- On unit representatives the vertical form is Im⟨u,v⟩/π. -/
theorem inclusion_vertical_fs (h : DifferentiableAt ℝ A x) (hw : ‖w‖ = 1)
    (u v : F) (hu : ⟪w,u⟫_ℂ = 0) (hv : ⟪w,v⟫_ℂ = 0) :
    chernForm ((-1 : ℝ) • coefficient A) (x,j w) (0,j u) (0,j v) =
      (⟪u,v⟫_ℂ).im / Real.pi := by
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  refine (inclusion_pullback A j h hn (0,u) (0,v)).trans ?_
  rw [vertical_fs _ (induced_differentiable A j h) hn u v hu hv, hw, one_pow, mul_one]

/-- Characterization by orthogonality to the vertical tangent of the
subbundle, for the pullback of the ambient curvature. -/
theorem inclusion_horizontal_unique (h : DifferentiableAt ℝ A x) (hw : w ≠ 0)
    (hu : unitaryAt A x) (u : B × F) (ho : ⟪w,u.2 + induced A j x u.1 w⟫_ℂ = 0)
    (horth : ∀ v : F, ⟪w,v⟫_ℂ = 0 →
      chernForm ((-1 : ℝ) • coefficient A) (x,j w) (includeRep j u) (0,j v) = 0) :
    u = lift (induced A j) x w u.1 := by
  apply horizontal_unique _ (induced_differentiable A j h) hw (unitary_induced A j hu) u ho
  intro v hv
  exact (inclusion_pullback A j h hw u (0,v)).symm.trans (horth v hv)

end Subbundle

end NonlinearBKNMorphism.Subbundles.Projective537
