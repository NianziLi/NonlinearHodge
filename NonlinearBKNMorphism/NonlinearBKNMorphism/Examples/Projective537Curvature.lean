import NonlinearBKNMorphism.Examples.Projective537Trace

/-!
# Projectivized subbundles, §5.37 – horizontal curvature of the dual tautological line

We work in a unitary trivialization. A point of the punctured bundle
represents a line. Its horizontal lift is computed using the connection
on the subbundle. Differentiation of the projected connection recovers
the full curvature including the commutator of connection matrices.
-/

noncomputable section

namespace NonlinearBKNMorphism.Subbundles.Projective537

open MeasureTheory
open scoped LinearAlgebra.Projectivization InnerProductSpace

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Gauge (B E : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  B → B →L[ℝ] E →L[ℂ] E

variable (A : Gauge B E)

/-- The pullback connection matrix on the punctured bundle. -/
def pulled (y : B × E) (w : E) : (B × E) →L[ℝ] E :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).comp
    ((A y.1).comp (ContinuousLinearMap.fst ℝ B E))).flip w

theorem pulled_apply (y : B × E) (w : E) (u : B × E) :
    pulled A y w u = A y.1 u.1 w := rfl

/-- The scalar connection coefficient of the tautological line. -/
def coefficient : B × E → (B × E) [⋀^Fin 1]→L[ℝ] ℂ :=
  projectedConnection (pulled A) Prod.snd

theorem coefficient_eval (y : B × E) (u : Fin 1 → B × E) :
    coefficient A y u = (‖y.2‖^2)⁻¹ • ⟪y.2, (u 0).2 + A y.1 (u 0).1 y.2⟫_ℂ := by
  rw [coefficient, projectedConnection_apply, fderiv_snd]
  rfl

private def innerReal : E →L[ℝ] E →L[ℝ] ℂ where
  toFun x := (innerSL ℂ x).restrictScalars ℝ
  map_add' x y := by
    ext z
    exact inner_add_left _ _ _
  map_smul' r x := by
    ext z
    change ⟪r • x, z⟫_ℂ = r • ⟪x,z⟫_ℂ
    rw [← Complex.coe_smul]
    exact inner_smul_real_left _ _ _
  cont := (ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ).continuous.comp (innerSL ℂ).continuous

variable {x : B} {z : E}

theorem differentiable_coefficient (h : DifferentiableAt ℝ A x) (hz : z ≠ 0) :
    DifferentiableAt ℝ (coefficient A) (x,z) := by
  let p := (x,z)
  let t : ((B × E) →L[ℝ] ℂ) ≃ₗᵢ[ℝ] (B × E) [⋀^Fin 1]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.ofSubsingletonLIE 0
  let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  let f := (ContinuousLinearMap.flipₗᵢ ℝ (B × E) E E).toContinuousLinearEquiv.toContinuousLinearMap
  have hs : DifferentiableAt ℝ (@Prod.snd B E) p := differentiableAt_snd
  have ha : DifferentiableAt ℝ A (Prod.fst p) := h
  have hg := ha.comp p (differentiableAt_fst (𝕜 := ℝ) (p := p))
  have hR := (differentiableAt_const (c := R)).clm_comp
    (hg.clm_comp (differentiableAt_const (c := ContinuousLinearMap.fst ℝ B E)))
  have hF := f.differentiableAt.comp p hR
  have h₁ : DifferentiableAt ℝ (fun y : B × E => pulled A y y.2) p := hF.clm_apply hs
  have h₂ := (hs.norm_sq ℂ).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  have h₃ := (innerReal.differentiableAt.comp p hs).clm_comp
    ((differentiableAt_const (c := ContinuousLinearMap.snd ℝ B E)).add h₁)
  unfold coefficient projectedConnection
  simp only [fderiv_snd]
  exact t.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp p (h₂.smul h₃)

/-- Curvature of a matrix connection in a local frame. -/
def curvature (x a b : B) : E →L[ℂ] E :=
  fderiv ℝ A x a b - fderiv ℝ A x b a + (A x a).comp (A x b) - (A x b).comp (A x a)

/-- Horizontal vectors in the bundle of nonzero representatives. -/
def lift (x : B) (z : E) (a : B) : B × E := (a, -A x a z)

private theorem horizontal_derivative (h : DifferentiableAt ℝ A x) (hz : z ≠ 0)
    (a b : B) :
    fderiv ℝ (fun y => coefficient A y ![lift A x z b]) (x,z) (lift A x z a) =
      (‖z‖^2)⁻¹ • ⟪z, -(A x b (A x a z)) + fderiv ℝ A x a b z⟫_ℂ := by
  let p := (x,z)
  let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hs : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ B E) p := hasFDerivAt_snd
  have ha : DifferentiableAt ℝ A (Prod.fst p) := h
  have hf := ((ha.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) b p))
  have hv := ((R.hasFDerivAt.comp p hf).clm_apply hs).const_add (-A x b z)
  have hn := ((hs.differentiableAt.norm_sq ℂ).inv
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))).hasFDerivAt
  have hd := (hn.fun_smul (hs.inner ℂ hv)).fderiv
  simp only [coefficient_eval]
  refine (DFunLike.congr_fun hd (lift A x z a)).trans ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.flip_apply]
  change (‖z‖ ^ 2)⁻¹ •
      (⟪z, A x b (-A x a z) + (A x 0 + fderiv ℝ A x a b) z⟫_ℂ +
        ⟪-A x a z, -A x b z + A x b z⟫_ℂ) +
        _ • ⟪z, -A x b z + A x b z⟫_ℂ = _
  simp

theorem horizontal_curvature (h : DifferentiableAt ℝ A x) (hz : z ≠ 0) (a b : B) :
    extDeriv (coefficient A) (x,z) ![lift A x z a, lift A x z b] =
      rayleigh (curvature A x a b).toLinearMap (Projectivization.mk ℂ z hz) := by
  rw [extDeriv_apply (differentiable_coefficient A h hz), Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  change fderiv ℝ (fun y => coefficient A y ![lift A x z b]) (x,z) (lift A x z a) +
    -fderiv ℝ (fun y => coefficient A y ![lift A x z a]) (x,z) (lift A x z b) = _
  rw [horizontal_derivative A h hz, horizontal_derivative A h hz, rayleigh_mk]
  simp only [ContinuousLinearMap.coe_coe, curvature,
    ContinuousLinearMap.comp_apply, add_apply, sub_apply,
    inner_add_right, inner_sub_right, inner_neg_right, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow, div_eq_mul_inv]
  ring

/-- Evaluation of the real Chern form of O(1) on horizontal vectors. -/
def lineForm (x a b : B) (p : ℙ ℂ E) : ℝ :=
  chernForm ((-1 : ℝ) • coefficient A) (x,p.rep) (lift A x p.rep a) (lift A x p.rep b)

theorem lineForm_eq (h : DifferentiableAt ℝ A x) (a b : B) (p : ℙ ℂ E) :
    lineForm A x a b p = (rayleigh (curvature A x a b).toLinearMap p).im / (2 * Real.pi) := by
  rw [lineForm, chernForm, extDeriv_smul, neg_smul, one_smul,
    ContinuousAlternatingMap.neg_apply, horizontal_curvature A h p.rep_ne_zero,
    Projectivization.mk_rep, Complex.neg_im, neg_neg]

/-- The trace representative of the first Chern class. -/
def firstChern (x a b : B) : ℝ :=
  -(LinearMap.trace ℂ E (curvature A x a b).toLinearMap).im / (2 * Real.pi)

variable [FiniteDimensional ℂ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (ℙ ℂ E)] [BorelSpace (ℙ ℂ E)]

theorem lineForm_integral (h : DifferentiableAt ℝ A x) (a b : B) :
    (∫ p, lineForm A x a b p ∂fs E) = -firstChern A x a b / Module.finrank ℂ E := by
  simp_rw [lineForm_eq A h]
  rw [projective_chern, firstChern]
  ring

theorem integrable_lineForm (h : DifferentiableAt ℝ A x) (a b : B) :
    Integrable (lineForm A x a b) (fs E) := by
  have h' : lineForm A x a b = fun p =>
      (rayleigh (curvature A x a b).toLinearMap p).im / (2 * Real.pi) :=
    funext (lineForm_eq A h a b)
  rw [h']
  exact (integrable_rayleigh _).im.div_const _

theorem transgressed_integral (h : DifferentiableAt ℝ A x) (a b : B) (ζ : ℝ) :
    (∫ p, (lineForm A x a b p - ζ) ∂fs E) =
      -firstChern A x a b / Module.finrank ℂ E - ζ := by
  rw [integral_sub (integrable_lineForm A h a b) (integrable_const _), lineForm_integral A h]
  simp

end NonlinearBKNMorphism.Subbundles.Projective537
