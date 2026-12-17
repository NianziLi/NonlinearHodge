import ComplexFiberBundle.Geometry.Twisting.RealLiftCorrection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
Li–Sheng, arXiv:2602.13838v3, Lemma 6.28, source line 2815,
citing CTW25, Lemma 5.19. This is the pointwise variation of the
adjoint that gives the term ((2i)⁻¹ Φμ)* in the energy variation.
We use the complexification and conjugation of the project's Lemma 6.1.
The parameter is real throughout.
-/

noncomputable section

open Complex (I)
open NzLean.VariationNonabelianHodgeStructure.Lemma61

namespace ComplexFiberBundle.Geometry.Energy.MovingType

set_option maxHeartbeats 2700000

abbrev Form (V W : Type*) [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℂ W] := Complexified V →ₗ[ℂ] W

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W]

private lemma castAction (r : ℝ) (w : W) : (r : ℂ) • w = r • w := by
  change (algebraMap ℝ ℂ r) • w = r • w
  rw [IsScalarTower.algebraMap_smul]

private def restrictionLinear (A : Form V W) : V →ₗ[ℝ] W where
  toFun x := A (realIn x)
  map_add' x y := by
    change A (realIn (x + y)) = A (realIn x) + A (realIn y)
    have e : realIn (x + y) = realIn x + realIn y := by
      apply complexified_ext <;> simp [realIn]
    rw [e, map_add]
  map_smul' r x := by
    change A (realIn (r • x)) = r • A (realIn x)
    have e : realIn (r • x) = (r : ℂ) • realIn x := by
      apply complexified_ext <;>
        simp only [realIn, realPart_parts, imagPart_parts,
          NzLean.VariationNonabelianHodgeStructure.Lemma61.realPart_smul,
          imagPart_smul, Complex.ofReal_re, Complex.ofReal_im,
          zero_smul, smul_zero, sub_zero, add_zero]
    rw [e, map_smul, castAction]

variable [FiniteDimensional ℝ V]

/-- Restriction to the real vectors gives normed real coordinates on forms. -/
def restrictForm (A : Form V W) : V →L[ℝ] W :=
  ⟨restrictionLinear A, (restrictionLinear A).continuous_of_finiteDimensional⟩

private def expandValue (L : V →L[ℝ] W) (z : Complexified V) : W :=
  L (realPart z) + I • L (imagPart z)

private lemma expandAdd (L : V →L[ℝ] W) (z w : Complexified V) :
    expandValue L (z + w) = expandValue L z + expandValue L w := by
  simp only [expandValue, realPart_add, imagPart_add, map_add, smul_add]
  abel

private lemma expandReal (L : V →L[ℝ] W) (r : ℝ) (z : Complexified V) :
    expandValue L ((r : ℂ) • z) = (r : ℂ) • expandValue L z := by
  simp only [expandValue,
    NzLean.VariationNonabelianHodgeStructure.Lemma61.realPart_smul,
    imagPart_smul, Complex.ofReal_re,
    Complex.ofReal_im, zero_smul, sub_zero, add_zero, map_smul, smul_add]
  rw [← castAction r (L (realPart z)), ← castAction r (L (imagPart z)),
    smul_comm I (r : ℂ)]

private lemma expandI (L : V →L[ℝ] W) (z : Complexified V) :
    expandValue L (I • z) = I • expandValue L z := by
  simp only [expandValue,
    NzLean.VariationNonabelianHodgeStructure.Lemma61.realPart_smul,
    imagPart_smul, Complex.I_re,
    Complex.I_im, zero_smul, one_smul, zero_sub, zero_add, map_neg,
    smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  exact add_comm _ _

/-- Complex-linear extension of a real-linear map to the complexification. -/
def extendForm (L : V →L[ℝ] W) : Form V W where
  toFun := expandValue L
  map_add' := expandAdd L
  map_smul' a z := by
    change expandValue L (a • z) = a • expandValue L z
    obtain ⟨r, s, ha⟩ : ∃ r s : ℝ, a = (r : ℂ) + (s : ℂ) * I :=
      ⟨a.re, a.im, (Complex.re_add_im a).symm⟩
    rw [ha]
    simp only [add_smul, mul_smul, expandAdd, expandReal, expandI]

lemma restrict_extend (L : V →L[ℝ] W) : restrictForm (extendForm L) = L := by
  apply ContinuousLinearMap.ext
  intro x
  change L x + I • L 0 = L x
  rw [map_zero, smul_zero, add_zero]

lemma extend_restrict (A : Form V W) : extendForm (restrictForm A) = A := by
  apply LinearMap.ext
  intro z
  change A (realIn (realPart z)) + I • A (realIn (imagPart z)) = A z
  rw [← map_smul, ← map_add]
  apply congrArg A
  apply complexified_ext <;> simp [realIn]

private lemma realExt {A B : Form V W}
    (h : ∀ x, A (realIn x) = B (realIn x)) : A = B := by
  have e : restrictForm A = restrictForm B := by
    apply ContinuousLinearMap.ext
    intro x
    exact h x
  rw [← extend_restrict A, ← extend_restrict B, e]

/-- The derivative at zero in the real coordinates above, extended
complex-linearly to the entire complexified space. -/
def formDeriv (Φ : ℝ → Form V W) : Form V W :=
  extendForm (deriv (fun t => restrictForm (Φ t)) 0)

private lemma hasFormDeriv {Φ : ℝ → Form V W}
    (h : DifferentiableAt ℝ (fun t => restrictForm (Φ t)) 0) :
    HasDerivAt (fun t => restrictForm (Φ t)) (restrictForm (formDeriv Φ)) 0 := by
  rw [formDeriv, restrict_extend]
  exact h.hasDerivAt

private lemma formDeriv_eq {Φ : ℝ → Form V W} {B : Form V W}
    (h : HasDerivAt (fun t => restrictForm (Φ t)) (restrictForm B) 0) :
    formDeriv Φ = B := by
  rw [formDeriv, h.deriv, extend_restrict]

private lemma evalFixed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E →L[ℝ] F} {B : E →L[ℝ] F}
    (h : HasDerivAt A B 0) (x : E) :
    HasDerivAt (fun t => A t x) (B x) 0 := by
  have hx : HasDerivAt (fun _ : ℝ => x) 0 0 := hasDerivAt_const _ _
  simpa only [map_zero, add_zero] using h.clm_apply hx

private lemma derivI {f : ℝ → W} {w : W} (h : HasDerivAt f w 0) :
    HasDerivAt (fun t => I • f t) (I • w) 0 := by
  let L : W →L[ℝ] W :=
    { toFun := fun x => I • x
      map_add' := fun x y => smul_add I x y
      map_smul' := by
        intro r x
        change I • (r • x) = r • (I • x)
        rw [← castAction r x, ← castAction r (I • x), smul_comm I (r : ℂ)]
      cont := continuous_const.smul continuous_id }
  have hc : HasDerivAt (fun _ : ℝ => L) 0 0 := hasDerivAt_const _ _
  have hv := hc.clm_apply h
  change HasDerivAt (fun t => L (f t)) ((0 : W) + L w) 0 at hv
  rw [zero_add] at hv
  exact hv

/-- The coordinate derivative evaluates to the ordinary derivative at
every fixed complexified vector. -/
lemma hasDerivAt_value {Φ : ℝ → Form V W}
    (h : DifferentiableAt ℝ (fun t => restrictForm (Φ t)) 0)
    (z : Complexified V) :
    HasDerivAt (fun t => Φ t z) (formDeriv Φ z) 0 := by
  have e : (fun t => Φ t z) = fun t =>
      restrictForm (Φ t) (realPart z) + I • restrictForm (Φ t) (imagPart z) := by
    funext t
    exact congrArg (fun A : Form V W => A z) (extend_restrict (Φ t)).symm
  rw [e]
  exact (evalFixed h.hasDerivAt (realPart z)).add
    (derivI (evalFixed h.hasDerivAt (imagPart z)))

/-- A conjugate-linear involution on the coefficient space. The real
linear maps are continuous in finite dimension. -/
def IsConjugation (σ : W →L[ℝ] W) : Prop :=
  (∀ (a : ℂ) (w : W), σ (a • w) = starRingEnd ℂ a • σ w) ∧
  Function.Involutive σ

private lemma barAdd (z w : Complexified V) : bar (z + w) = bar z + bar w := by
  apply complexified_ext <;> simp [bar] <;> abel

private lemma barScalar (a : ℂ) (z : Complexified V) :
    bar (a • z) = starRingEnd ℂ a • bar z := by
  apply complexified_ext <;>
    simp only [bar, realPart_parts, imagPart_parts,
      NzLean.VariationNonabelianHodgeStructure.Lemma61.realPart_smul, imagPart_smul,
      Complex.conj_re, Complex.conj_im, neg_smul, smul_neg, neg_neg] <;> abel

/-- The adjoint convention in the variation formula is A*(z) = σ(A(z̄)). -/
def adjoint (σ : W →L[ℝ] W) (hσ : IsConjugation σ) (A : Form V W) : Form V W where
  toFun z := σ (A (bar z))
  map_add' z w := by
    change σ (A (bar (z + w))) = σ (A (bar z)) + σ (A (bar w))
    rw [barAdd, map_add, map_add]
  map_smul' a z := by
    change σ (A (bar (a • z))) = a • σ (A (bar z))
    rw [barScalar, map_smul, hσ.1]
    simp

lemma adjoint_involutive (σ : W →L[ℝ] W) (hσ : IsConjugation σ)
    (A : Form V W) : adjoint σ hσ (adjoint σ hσ A) = A := by
  apply LinearMap.ext
  intro z
  have hb : bar (bar z) = z := by
    apply complexified_ext <;> simp [bar]
  change σ (σ (A (bar (bar z)))) = A z
  rw [hb]
  exact hσ.2 (A z)

private lemma restrict_adjoint (σ : W →L[ℝ] W) (hσ : IsConjugation σ)
    (A : Form V W) : restrictForm (adjoint σ hσ A) = σ.comp (restrictForm A) := by
  apply ContinuousLinearMap.ext
  intro x
  have hb : bar (realIn x) = realIn x := by
    apply complexified_ext <;> simp [bar, realIn]
  change σ (A (bar (realIn x))) = σ (A (realIn x))
  rw [hb]

lemma adjoint_hasDeriv (σ : W →L[ℝ] W) (hσ : IsConjugation σ)
    {Φ : ℝ → Form V W}
    (hΦ : DifferentiableAt ℝ (fun t => restrictForm (Φ t)) 0) :
    HasDerivAt (fun t => restrictForm (adjoint σ hσ (Φ t)))
      (restrictForm (adjoint σ hσ (formDeriv Φ))) 0 := by
  have hs : HasDerivAt (fun _ : ℝ => σ) 0 0 := hasDerivAt_const _ _
  have hz : (0 : W →L[ℝ] W).comp (restrictForm (Φ 0)) = (0 : V →L[ℝ] W) := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have h := hs.clm_comp (hasFormDeriv hΦ)
  rw [hz, zero_add] at h
  simpa only [restrict_adjoint] using h

/-- Projection onto the negative imaginary eigenspace, (1+iJ)/2. -/
def proj01 (K : V →ₗ[ℝ] V) : Complexified V →ₗ[ℂ] Complexified V :=
  (2 : ℂ)⁻¹ • (LinearMap.id + I • complexify K)

/-- Projection onto the positive imaginary eigenspace, (1-iJ)/2. -/
def proj10 (K : V →ₗ[ℝ] V) : Complexified V →ₗ[ℂ] Complexified V :=
  (2 : ℂ)⁻¹ • (LinearMap.id + (-I) • complexify K)

private lemma complexSquare (K : V →ₗ[ℝ] V) (hK : ∀ x, K (K x) = -x)
    (z : Complexified V) : complexify K (complexify K z) = -z := by
  apply complexified_ext
  · exact hK (realPart z)
  · exact hK (imagPart z)

lemma proj01_eigen (K : V →ₗ[ℝ] V) (hK : ∀ x, K (K x) = -x)
    (z : Complexified V) : complexify K (proj01 K z) = (-I) • proj01 K z := by
  change complexify K ((2 : ℂ)⁻¹ • (z + I • complexify K z)) =
    (-I) • ((2 : ℂ)⁻¹ • (z + I • complexify K z))
  rw [map_smul, map_add, map_smul, complexSquare K hK z,
    smul_comm (-I) ((2 : ℂ)⁻¹), smul_add (-I), smul_smul (-I) I,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, smul_neg, add_comm]

lemma proj10_mem (K : V →ₗ[ℝ] V) (hK : ∀ x, K (K x) = -x)
    (z : Complexified V) : proj10 K z ∈ holSpace K := by
  rw [mem_holSpace]
  change complexify K ((2 : ℂ)⁻¹ • (z + (-I) • complexify K z)) =
    I • ((2 : ℂ)⁻¹ • (z + (-I) • complexify K z))
  rw [map_smul, map_add, map_smul, complexSquare K hK z,
    smul_comm I ((2 : ℂ)⁻¹), smul_add I, smul_smul I (-I),
    mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_smul, smul_neg,
    neg_neg, add_comm]

lemma projection_sum (K : V →ₗ[ℝ] V) (z : Complexified V) :
    proj10 K z + proj01 K z = z := by
  change (2 : ℂ)⁻¹ • (z + (-I) • complexify K z) +
    (2 : ℂ)⁻¹ • (z + I • complexify K z) = z
  rw [← smul_add, neg_smul]
  have e : (z + -(I • complexify K z)) + (z + I • complexify K z) = z + z := by
    abel
  rw [e, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

private lemma proj01_fixed (K : V →ₗ[ℝ] V) (z : Complexified V)
    (hz : complexify K z = (-I) • z) : proj01 K z = z := by
  change (2 : ℂ)⁻¹ • (z + I • complexify K z) = z
  rw [hz, smul_smul I (-I), mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

private lemma proj01_zero (K : V →ₗ[ℝ] V) (z : Complexified V)
    (hz : z ∈ holSpace K) : proj01 K z = 0 := by
  change (2 : ℂ)⁻¹ • (z + I • complexify K z) = 0
  rw [(mem_holSpace K z).mp hz, smul_smul I I, Complex.I_mul_I,
    neg_one_smul, add_neg_cancel, smul_zero]

private lemma barComplexify (K : V →ₗ[ℝ] V) (z : Complexified V) :
    bar (complexify K z) = complexify K (bar z) := by
  apply complexified_ext
  · rfl
  · exact (map_neg K (imagPart z)).symm

lemma bar_proj10 (K : V →ₗ[ℝ] V) (z : Complexified V) :
    bar (proj10 K z) = proj01 K (bar z) := by
  change bar ((2 : ℂ)⁻¹ • (z + (-I) • complexify K z)) =
    (2 : ℂ)⁻¹ • (bar z + I • complexify K (bar z))
  rw [barScalar, barAdd, barScalar, barComplexify]
  simp only [map_inv₀, map_ofNat, map_neg, Complex.conj_I, neg_neg]

private lemma complexify_realIn (K : V →ₗ[ℝ] V) (x : V) :
    complexify K (realIn x) = realIn (K x) := by
  apply complexified_ext
  · rfl
  · exact map_zero K

/-- Differentiation of J(t)² = -1 gives anticommutation on the complexification. -/
private lemma linearizedSquare {J : ℝ → V →L[ℝ] V}
    (hJ : DifferentiableAt ℝ J 0) (hsq : ∀ t x, J t (J t x) = -x)
    (z : Complexified V) :
    complexify (deriv J 0).toLinearMap (complexify (J 0).toLinearMap z) +
      complexify (J 0).toLinearMap (complexify (deriv J 0).toLinearMap z) = 0 := by
  have anti (x : V) : deriv J 0 (J 0 x) + J 0 (deriv J 0 x) = 0 := by
    have h := hJ.hasDerivAt.clm_apply (evalFixed hJ.hasDerivAt x)
    have e : (fun t => J t (J t x)) = (fun _ : ℝ => -x) :=
      funext fun t => hsq t x
    rw [e] at h
    exact h.unique (hasDerivAt_const _ _)
  apply complexified_ext
  · exact anti (realPart z)
  · exact anti (imagPart z)

/-- Differentiate Φ(t)J(t) = iΦ(t) on real vectors, then extend by complex linearity. -/
private lemma linearizedType {J : ℝ → V →L[ℝ] V} {Φ : ℝ → Form V W}
    (hJ : DifferentiableAt ℝ J 0)
    (hΦ : DifferentiableAt ℝ (fun t => restrictForm (Φ t)) 0)
    (ht : ∀ t z, Φ t (complexify (J t).toLinearMap z) = I • Φ t z)
    (z : Complexified V) :
    formDeriv Φ (complexify (J 0).toLinearMap z) +
      Φ 0 (complexify (deriv J 0).toLinearMap z) = I • formDeriv Φ z := by
  have e : (formDeriv Φ).comp (complexify (J 0).toLinearMap) +
      (Φ 0).comp (complexify (deriv J 0).toLinearMap) = I • formDeriv Φ := by
    apply realExt
    intro x
    change formDeriv Φ (complexify (J 0).toLinearMap (realIn x)) +
      Φ 0 (complexify (deriv J 0).toLinearMap (realIn x)) = I • formDeriv Φ (realIn x)
    rw [complexify_realIn, complexify_realIn]
    have hd : HasDerivAt (fun t => restrictForm (Φ t) (J t x))
        (restrictForm (formDeriv Φ) (J 0 x) + restrictForm (Φ 0) (deriv J 0 x)) 0 :=
      (hasFormDeriv hΦ).clm_apply (evalFixed hJ.hasDerivAt x)
    have he : (fun t => restrictForm (Φ t) (J t x)) =
        fun t => I • restrictForm (Φ t) x := by
      funext t
      have hx := ht t (realIn x)
      rw [complexify_realIn] at hx
      exact hx
    rw [he] at hd
    exact hd.unique (derivI (evalFixed (hasFormDeriv hΦ) x))
  exact congrArg (fun A : Form V W => A z) e

private lemma solveMixed {w b : W} (h : (-I) • w + b = I • w) :
    w = ((2 : ℂ) * I)⁻¹ • b := by
  rw [neg_smul] at h
  have hb : b = ((2 : ℂ) * I) • w := by
    rw [mul_smul, two_smul]
    calc
      b = I • w + (-(I • w) + b) := by abel
      _ = I • w + I • w := by rw [h]
  have hn : (2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  rw [hb, inv_smul_smul₀ hn]

/-- Variation of the moving-type form and its adjoint. The map μ here is
already extended by zero on the positive imaginary eigenspace. The first
three conclusions identify that extension and its range. Precomposition
with the two fixed projections takes the indicated components of the
derivatives. The scalar factor stays inside the adjoint. -/
theorem adjointVariation [FiniteDimensional ℂ W]
    (_dimV : Module.finrank ℝ V = 2)
    (σ : W →L[ℝ] W) (hσ : IsConjugation σ)
    (J : ℝ → V →L[ℝ] V) (Φ : ℝ → Form V W)
    (hJ : DifferentiableAt ℝ J 0)
    (hΦ : DifferentiableAt ℝ (fun t => restrictForm (Φ t)) 0)
    (hsq : ∀ t x, J t (J t x) = -x)
    (ht : ∀ t z, Φ t (complexify (J t).toLinearMap z) = I • Φ t z) :
    let K := (J 0).toLinearMap
    let D := (deriv J 0).toLinearMap
    let μ := (complexify D).comp (proj01 K)
    let B : Form V W := ((2 : ℂ) * I)⁻¹ • ((Φ 0).comp μ)
    (∀ z, complexify K z = (-I) • z → μ z = complexify D z) ∧
    (∀ z, z ∈ holSpace K → μ z = 0) ∧
    (∀ z, μ z ∈ holSpace K) ∧
    (formDeriv Φ).comp (proj01 K) = B ∧
    HasDerivAt (fun t => restrictForm (adjoint σ hσ (Φ t)))
      (restrictForm (adjoint σ hσ (formDeriv Φ))) 0 ∧
    (formDeriv (fun t => adjoint σ hσ (Φ t))).comp (proj10 K) = adjoint σ hσ B := by
  intro K D μ B
  have hp (z : Complexified V) : complexify K (proj01 K z) = (-I) • proj01 K z :=
    proj01_eigen K (hsq 0) z
  have hfirst : (formDeriv Φ).comp (proj01 K) = B := by
    apply LinearMap.ext
    intro z
    change formDeriv Φ (proj01 K z) =
      ((2 : ℂ) * I)⁻¹ • Φ 0 (complexify D (proj01 K z))
    apply solveMixed
    have h : formDeriv Φ (complexify K (proj01 K z)) +
        Φ 0 (complexify D (proj01 K z)) = I • formDeriv Φ (proj01 K z) :=
      linearizedType hJ hΦ ht (proj01 K z)
    rw [hp z, map_smul] at h
    exact h
  have hstar := adjoint_hasDeriv σ hσ hΦ
  refine ⟨?_, ?_, ?_, hfirst, hstar, ?_⟩
  · intro z hz
    change complexify D (proj01 K z) = complexify D z
    rw [proj01_fixed K z hz]
  · intro z hz
    change complexify D (proj01 K z) = 0
    rw [proj01_zero K z hz, map_zero]
  · intro z
    rw [mem_holSpace]
    have h : complexify D (complexify K (proj01 K z)) +
        complexify K (complexify D (proj01 K z)) = 0 :=
      linearizedSquare hJ hsq (proj01 K z)
    rw [hp z, map_smul, neg_smul, add_comm, ← sub_eq_add_neg] at h
    exact sub_eq_zero.mp h
  · rw [formDeriv_eq hstar, ← hfirst]
    apply LinearMap.ext
    intro z
    change σ (formDeriv Φ (bar (proj10 K z))) =
      σ (formDeriv Φ (proj01 K (bar z)))
    rw [bar_proj10]

end ComplexFiberBundle.Geometry.Energy.MovingType

end