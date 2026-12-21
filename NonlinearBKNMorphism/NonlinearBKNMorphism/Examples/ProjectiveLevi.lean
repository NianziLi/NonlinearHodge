import NonlinearBKNMorphism.Examples.Projective537Vertical
import NonlinearBKNMorphism.Geometry.Correspondence.HyperplaneForm

/-!
# The dual tautological curvature from a Hermitian logarithmic weight

In a unitary gauge a local representative of a holomorphic line is
covariantly holomorphic. Thus the projected connection is the complex
linear part of the differential of the logarithmic squared norm. Its
dual curvature is obtained from the real Levi form.
-/

noncomputable section

namespace NonlinearBKNMorphism.Subbundles.Projective537

open scoped InnerProductSpace ContDiff Topology
open Filter Coupling.Global Subfibrations

variable {B E T : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup T] [NormedSpace ℂ T] [NormedSpace ℝ T] [IsScalarTower ℝ ℂ T]

theorem chern_log_weight {φ : T → ℝ} {x : T} (h : ContDiffAt ℝ ∞ φ x)
    {L : T → T [⋀^Fin 1]→L[ℝ] ℂ}
    (he : ∀ᶠ y in 𝓝 x, ∀ v, L y ![v] = ProjectiveMonodromy.lineForm φ y v) (u v : T) :
    -chernForm L x u v = levi φ x ![u,v] / (4 * Real.pi) := by
  let C := ProjectiveMonodromy.lineForm φ
  have hd : DifferentiableAt ℝ C x := ProjectiveMonodromy.lineForm_diff (h.of_le (by simp))
  let j : (T →L[ℝ] ℂ) ≃ₗᵢ[ℝ] T [⋀^Fin 1]→L[ℝ] ℂ :=
    ContinuousAlternatingMap.ofSubsingletonLIE 0
  let R := ContinuousLinearMap.restrictScalarsL ℂ T ℂ ℝ ℝ
  have hl : DifferentiableAt ℝ L x := by
    apply (j.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x
      (R.differentiableAt.comp x hd)).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    ext w
    have hw : w = ![w 0] := funext fun i => by fin_cases i; rfl
    rw [hw]
    exact hy _
  have h' (a b : T) : fderiv ℝ (fun y => L y ![a]) x b = fderiv ℝ C x b a := by
    let r := (ContinuousLinearMap.apply ℂ ℂ a).restrictScalars ℝ
    have ht : (fun y => L y ![a]) =ᶠ[𝓝 x] r ∘ C := he.mono fun _ hy => hy a
    rw [ht.fderiv_eq,(r.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl
  have ha : extDeriv L x ![u,v] = -(Complex.I * ((-(levi φ x ![u,v] / 2) : ℝ) : ℂ)) := by
    rw [extDeriv_apply hl,Fin.sum_univ_two]
    simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
    rw [show Fin.removeNth 0 ![u,v] = ![v] from funext fun i => by fin_cases i; rfl,
        show Fin.removeNth 1 ![u,v] = ![u] from funext fun i => by fin_cases i; rfl]
    change fderiv ℝ (fun y => L y ![v]) x u + -fderiv ℝ (fun y => L y ![u]) x v = _
    rw [h',h',← sub_eq_add_neg,← neg_sub,ProjectiveMonodromy.lineForm_levi h]
  rw [chernForm,ha,Complex.neg_im,Complex.I_mul_im,Complex.ofReal_re]
  ring

variable (A : Gauge B E) (f : T → B × E) {x : T}

/-- Covariant derivative of a representative in a unitary frame. -/
def covariant (x v : T) : E :=
  (fderiv ℝ f x v).2 + A (f x).1 (fderiv ℝ f x v).1 (f x).2

def logWeight (x : T) : ℝ := Real.log (‖(f x).2‖ ^ 2)

omit [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T] in
private theorem covariant_re (h : DifferentiableAt ℝ f x) (hn : (f x).2 ≠ 0)
    (hu : unitaryAt A (f x).1) (v : T) :
    ((‖(f x).2‖ ^ 2)⁻¹ • ⟪(f x).2,covariant A f x v⟫_ℂ).re =
      fderiv ℝ (logWeight f) x v / 2 := by
  have h₀ := congrArg Complex.re (hu (fderiv ℝ f x v).1 (f x).2 (f x).2)
  rw [Complex.add_re,← inner_conj_symm,Complex.conj_re,Complex.zero_re] at h₀
  have h₁ : (⟪(f x).2,A (f x).1 (fderiv ℝ f x v).1 (f x).2⟫_ℂ).re = 0 := by linarith
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have h₂ := (((hasFDerivAt_snd (𝕜 := ℝ) (p := f x)).comp x h.hasFDerivAt).norm_sq.log
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).fderiv
  simp only [Function.comp_apply] at h₂
  unfold logWeight
  rw [h₂,covariant,inner_add_right,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.add_re,h₁,smul_apply,smul_apply,
    ContinuousLinearMap.comp_apply,innerSL_apply_apply,real_inner_eq_re_inner ℂ]
  change _ = (‖(f x).2‖ ^ 2)⁻¹ * (2 • (⟪(f x).2,(fderiv ℝ f x v).2⟫_ℂ).re) / 2
  simp only [two_smul]
  ring

theorem projected_log_weight (h : DifferentiableAt ℝ f x) (hn : (f x).2 ≠ 0)
    (hu : unitaryAt A (f x).1)
    (hh : ∀ v, covariant A f x (Complex.I • v) = Complex.I • covariant A f x v) (v : T) :
    lineConnection (pulled A) Prod.snd f x ![v] =
      ProjectiveMonodromy.lineForm (logWeight f) x v := by
  rw [projected_pullback _ _ _ differentiableAt_snd h]
  change coefficient A (f x) (fderiv ℝ f x ∘ ![v]) = _
  rw [coefficient_eval]
  change (‖(f x).2‖ ^ 2)⁻¹ • ⟪(f x).2,covariant A f x v⟫_ℂ = _
  apply Complex.ext
  · rw [ProjectiveMonodromy.lineForm_re,covariant_re A f h hn hu]
  · rw [ProjectiveMonodromy.lineForm_im,← covariant_re A f h hn hu,hh,inner_smul_right,
      Complex.real_smul,Complex.real_smul, mul_left_comm,Complex.I_mul_re,neg_neg]


/-- The dual tautological Chern form is the normalized real Levi
form of the squared-norm logarithm. -/
theorem levi_curvature (h : ContDiffAt ℝ ∞ f x)
    (ha : DifferentiableAt ℝ A (f x).1) (hn : (f x).2 ≠ 0)
    (hu : ∀ᶠ y in 𝓝 x, unitaryAt A (f y).1)
    (hh : ∀ᶠ y in 𝓝 x, ∀ v, covariant A f y (Complex.I • v) = Complex.I • covariant A f y v)
    (u v : T) :
    chernForm ((-1 : ℝ) • coefficient A) (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) =
      levi (logWeight f) x ![u,v] / (4 * Real.pi) := by
  have hw : ContDiffAt ℝ ∞ (logWeight f) x :=
    (h.snd.norm_sq ℂ).log (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  refine (chern_pullback (pulled A) Prod.snd f contDiffAt_snd (h.of_le (by simp))
    (differentiable_coefficient A ha hn) u v).trans ?_
  apply chern_log_weight hw
  filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by simp),h.snd.continuousAt.eventually_ne hn,hu,hh]
    with y hy hn hu hh
  exact projected_log_weight A f (hy.differentiableAt (by simp)) hn hu hh

end NonlinearBKNMorphism.Subbundles.Projective537
