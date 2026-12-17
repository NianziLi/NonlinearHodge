import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
The planar calculus for the fixed-fiber Green identity in the proof of
Proposition 6.25 of arXiv:2602.13838v3. The normalization of the
antiholomorphic derivative agrees with HarmonicAdjointSwap.barCoord.
-/

noncomputable section

open Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate BigOperators

namespace ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

section VectorCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E]

def dbar (u : ℂ → E) (z : ℂ) : E :=
  (2 : ℂ)⁻¹ • (fderiv ℝ u z 1 + I • fderiv ℝ u z I)

lemma dbar_congr {u v : ℂ → E} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    dbar u z = dbar v z := by
  unfold dbar
  rw [h.fderiv_eq]

lemma dbar_sub {u v : ℂ → E} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    dbar (fun w => u w - v w) z = dbar u z - dbar v z := by
  have h : HasFDerivAt (fun w => u w - v w)
      (fderiv ℝ u z - fderiv ℝ v z) z :=
    hu.hasFDerivAt.sub hv.hasFDerivAt
  simp only [dbar, h.fderiv, ContinuousLinearMap.sub_apply, smul_sub, smul_add]
  abel

variable [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]

private def realPair (B : E →L[ℂ] E →L[ℂ] ℂ) :
    E →L[ℝ] E →L[ℝ] ℂ := by
  let q : E →ₗ[ℝ] (E →L[ℝ] ℂ) :=
    { toFun := fun x => (B x).restrictScalars ℝ
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro t
        exact congrArg (fun T : E →L[ℂ] ℂ => T t) (B.map_add x y)
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro t
        exact congrArg (fun T : E →L[ℂ] ℂ => T t)
          ((B.restrictScalars ℝ).map_smul r x) }
  exact ⟨q, q.continuous_of_finiteDimensional⟩

lemma smooth_pair (B : E →L[ℂ] E →L[ℂ] ℂ)
    {u v : ℂ → E} {z : ℂ}
    (hu : ContDiffAt ℝ 1 u z) (hv : ContDiffAt ℝ 1 v z) :
    ContDiffAt ℝ 1 (fun w => B (u w) (v w)) z := by
  let q := realPair B
  have hq : ContDiffAt ℝ 1 (fun w => q (u w)) z :=
    q.contDiff.contDiffAt.comp z hu
  exact hq.clm_apply hv

private lemma pair_derivative (B : E →L[ℂ] E →L[ℂ] ℂ)
    {u v : ℂ → E} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (r : ℂ) :
    fderiv ℝ (fun w => B (u w) (v w)) z r =
      B (u z) (fderiv ℝ v z r) + B (fderiv ℝ u z r) (v z) := by
  let q := realPair B
  have hq : HasFDerivAt (fun w => q (u w)) (q.comp (fderiv ℝ u z)) z :=
    q.hasFDerivAt.comp z hu.hasFDerivAt
  change fderiv ℝ (fun w => q (u w) (v w)) z r =
    q (u z) (fderiv ℝ v z r) + q (fderiv ℝ u z r) (v z)
  rw [(hq.clm_apply hv.hasFDerivAt).fderiv] <;> simp

lemma dbar_pair (B : E →L[ℂ] E →L[ℂ] ℂ)
    {u v : ℂ → E} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    dbar (fun w => B (u w) (v w)) z =
      B (dbar u z) (v z) + B (u z) (dbar v z) := by
  unfold dbar
  rw [pair_derivative B hu hv 1, pair_derivative B hu hv I]
  simp only [map_smul, map_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

end VectorCalculus

lemma dbar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w * g w) z = dbar f z * g z + f z * dbar g z :=
  dbar_pair (ContinuousLinearMap.mul ℂ ℂ) hf hg

lemma dbar_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w + g w) z = dbar f z + dbar g z := by
  have h : HasFDerivAt (fun w => f w + g w)
      (fderiv ℝ f z + fderiv ℝ g z) z :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  simp only [dbar, h.fderiv, ContinuousLinearMap.add_apply, smul_eq_mul]
  ring

lemma dbar_sum {α : Type*} (s : Finset α) (f : α → ℂ → ℂ) {z : ℂ}
    (h : ∀ a, DifferentiableAt ℝ (f a) z) :
    DifferentiableAt ℝ (fun w => ∑ a ∈ s, f a w) z ∧
    dbar (fun w => ∑ a ∈ s, f a w) z = ∑ a ∈ s, dbar (f a) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨by apply differentiableAt_const, by simp [dbar]⟩
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine ⟨(h a).add ih.1, ?_⟩
    rw [dbar_add (h a) ih.1, ih.2]

lemma continuous_dbar {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 1 f z) :
    ContinuousAt (dbar f) z := by
  have hd : ContinuousAt (fderiv ℝ f) z := by
    first
    | exact hf.continuousAt_fderiv (by simp)
    | exact (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have h1 : ContinuousAt (fun w => fderiv ℝ f w 1) z :=
    hd.clm_apply continuousAt_const
  have hI : ContinuousAt (fun w => fderiv ℝ f w I) z :=
    hd.clm_apply continuousAt_const
  change ContinuousAt (fun w => (2 : ℂ)⁻¹ *
    (fderiv ℝ f w 1 + I * fderiv ℝ f w I)) z
  exact continuousAt_const.mul (h1.add (continuousAt_const.mul hI))

lemma hol_fderiv {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (v : ℂ) : fderiv ℝ g z v = v * deriv g z := by
  exact congrArg (fun A : ℂ →L[ℝ] ℂ => A v)
    (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv

lemma dbar_hol {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    dbar g z = 0 := by
  simp only [dbar, hol_fderiv hg, smul_eq_mul, one_mul]
  rw [← mul_assoc I I, I_mul_I, neg_one_mul, add_neg_cancel, mul_zero]

private lemma real_linear_components (A : ℂ →L[ℝ] ℂ) (c : ℂ) :
    A c + I * A (I * c) = conj c * (A 1 + I * A I) := by
  have h (v : ℂ) : A v = v.re • A 1 + v.im • A I := by
    have hv : v.re • (1 : ℂ) + v.im • I = v := by
      apply Complex.ext <;> simp [Complex.real_smul]
    rw [← map_smul, ← map_smul, ← map_add, hv]
  rw [h c, h (I * c)]
  apply Complex.ext <;>
    simp [Complex.real_smul, Complex.mul_re, Complex.mul_im] <;> ring

lemma dbar_comp {g f : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hf : DifferentiableAt ℝ f (g z)) :
    dbar (f ∘ g) z = conj (deriv g z) * dbar f (g z) := by
  unfold dbar
  rw [(hf.hasFDerivAt.comp z (hg.restrictScalars ℝ).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, hol_fderiv hg, one_mul, smul_eq_mul]
  rw [real_linear_components]
  ring

private lemma plane_det (A : ℂ →L[ℝ] ℂ) :
    A.det = (A 1).re * (A I).im - (A I).re * (A 1).im := by
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply] <;> rfl

lemma hol_abs_det {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    |(fderiv ℝ g z).det| =
      (deriv g z).re * (deriv g z).re + (deriv g z).im * (deriv g z).im := by
  rw [plane_det]
  simp only [hol_fderiv hg, one_mul, Complex.mul_re, Complex.mul_im,
    I_re, I_im, zero_mul, zero_sub, zero_add, neg_mul, sub_neg_eq_add]
  exact abs_of_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

/-- The real part of the antiholomorphic derivative of a canonical
one-form transforms by the absolute real Jacobian determinant. -/
lemma real_dbar_pull {g f : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hd : DifferentiableAt ℂ (deriv g) z)
    (hf : DifferentiableAt ℝ f (g z)) :
    (dbar (fun w => deriv g w * f (g w)) z).re =
      |(fderiv ℝ g z).det| * (dbar f (g z)).re := by
  have hc : DifferentiableAt ℝ (f ∘ g) z := hf.comp z (hg.restrictScalars ℝ)
  change (dbar (fun w => deriv g w * (f ∘ g) w) z).re = _
  rw [dbar_mul (hd.restrictScalars ℝ) hc, dbar_hol hd, zero_mul, zero_add,
    dbar_comp hg hf, hol_abs_det hg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma support_compact {F : Type*} [Zero F] {f : ℂ → F} {K : Set ℂ}
    (hK : IsCompact K) (h : ∀ z, z ∉ K → f z = 0) : HasCompactSupport f := by
  change IsCompact (closure (Function.support f))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro z hz
  by_contra hn
  exact hz (h z hn)

lemma sum_integrals {α : Type*} (s : Finset α) (g : α → ℂ → ℝ)
    (h : ∀ a, Integrable (g a) (volume : Measure ℂ)) :
    Integrable (fun z => ∑ a ∈ s, g a z) (volume : Measure ℂ) ∧
    (∫ z : ℂ, ∑ a ∈ s, g a z) = ∑ a ∈ s, ∫ z : ℂ, g a z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine ⟨(h a).add ih.1, ?_⟩
    rw [integral_add (h a) ih.1, ih.2]

private lemma integral_direction (f : ℂ → ℝ) (hf : ContDiff ℝ 1 f)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀ z, z ∉ K → f z = 0) (v : ℂ) :
    Integrable (fun z => fderiv ℝ f z v) (volume : Measure ℂ) ∧
    (∫ z : ℂ, fderiv ℝ f z v) = 0 := by
  have hfi : Integrable f (volume : Measure ℂ) :=
    hf.continuous.integrable_of_hasCompactSupport (support_compact hK hoff)
  have hd : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdo (z : ℂ) (hz : z ∉ K) : fderiv ℝ f z v = 0 := by
    have he : f =ᶠ[𝓝 z] fun _ => 0 := by
      have hn : z ∈ Kᶜ := hz
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with w hw
      exact hoff w hw
    rw [he.fderiv_eq]
    simp
  have hdi : Integrable (fun z => fderiv ℝ f z v) (volume : Measure ℂ) :=
    hd.integrable_of_hasCompactSupport (support_compact hK hdo)
  refine ⟨hdi, ?_⟩
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hdc : Differentiable ℝ (fun _ : ℂ => (1 : ℝ)) := by
    apply differentiable_const
  have he : (∫ z : ℂ, (1 : ℝ) * fderiv ℝ f z v) =
      -(∫ z : ℂ, fderiv ℝ (fun _ : ℂ => (1 : ℝ)) z v * f z) := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure ℂ)) (f := fun _ : ℂ => (1 : ℝ)) (g := f) (v := v)
      ?_ ?_ ?_ (fun z _ => hdc z) (fun z _ => hdf z)
    · simp
    · simpa only [one_mul] using hdi
    · simpa only [one_mul] using hfi
  simpa using he

/-- The compactly supported planar Green identity, obtained by
integrating each real directional derivative against the constant one. -/
theorem integral_real_dbar (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f)
    (K : Set ℂ) (hK : IsCompact K) (hoff : ∀ z, z ∉ K → f z = 0) :
    (∫ z : ℂ, (dbar f z).re) = 0 := by
  let u : ℂ → ℝ := fun z => (f z).re
  let v : ℂ → ℝ := fun z => (f z).im
  have hu : ContDiff ℝ 1 u := Complex.reCLM.contDiff.comp hf
  have hv : ContDiff ℝ 1 v := Complex.imCLM.contDiff.comp hf
  have hu0 (z : ℂ) (hz : z ∉ K) : u z = 0 := by simp [u, hoff z hz]
  have hv0 (z : ℂ) (hz : z ∉ K) : v z = 0 := by simp [v, hoff z hz]
  obtain ⟨i1, h1⟩ := integral_direction u hu K hK hu0 1
  obtain ⟨i2, h2⟩ := integral_direction v hv K hK hv0 I
  have hr (r : ℝ) (a b : ℂ) :
      ((r : ℂ) * (a + I * b)).re = r * (a.re - b.im) := by
    simp [Complex.mul_re, sub_eq_add_neg]
  have he (z : ℂ) : (dbar f z).re =
      (2 : ℝ)⁻¹ * (fderiv ℝ u z 1 - fderiv ℝ v z I) := by
    have hd := (hf.differentiable (by simp) z).hasFDerivAt
    have du : HasFDerivAt u (Complex.reCLM.comp (fderiv ℝ f z)) z :=
      Complex.reCLM.hasFDerivAt.comp z hd
    have dv : HasFDerivAt v (Complex.imCLM.comp (fderiv ℝ f z)) z :=
      Complex.imCLM.hasFDerivAt.comp z hd
    rw [du.fderiv, dv.fderiv]
    change ((2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)).re =
      (2 : ℝ)⁻¹ * ((fderiv ℝ f z 1).re - (fderiv ℝ f z I).im)
    rw [show (2 : ℂ)⁻¹ = (↑((2 : ℝ)⁻¹) : ℂ) by simp]
    exact hr _ _ _
  calc
    _ = ∫ z : ℂ, (2 : ℝ)⁻¹ * (fderiv ℝ u z 1 - fderiv ℝ v z I) :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = 0 := by
      rw [integral_const_mul, integral_sub i1 i2, h1, h2, sub_self, mul_zero]

end ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault

end
