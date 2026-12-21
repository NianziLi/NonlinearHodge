import NonlinearBKNMorphism.Geometry.Correspondence.AverageDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Commuting the antiholomorphic derivatives in time and in space

Both derivatives are real-linear projections of the ordinary differential
of a scalar function on a product. Their mixed derivatives agree by the
symmetry of the real Hessian. All statements are local at the given point.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open Filter Vanishing.Scalar
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]

/-- The antilinear part of the spatial derivative. -/
def orbitBarSpace (f : ℂ × E → ℂ) (z : ℂ × E) : E →L[ℝ] ℂ :=
  barPart (fderiv ℝ (fun y => f (z.1, y)) z.2)

/-- The coefficient of the antilinear time derivative. -/
def orbitBarTime (f : ℂ × E → ℂ) (z : ℂ × E) : ℂ :=
  barPart (fderiv ℝ (fun s => f (s, z.2)) z.1) 1

private def spacePart : ((ℂ × E) →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] ℂ) :=
  barPartCLM.comp ((ContinuousLinearMap.compL ℝ E (ℂ × E) ℂ).flip
    (ContinuousLinearMap.inr ℝ ℂ E))

private def timePart : ((ℂ × E) →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).comp
    (barPartCLM.comp ((ContinuousLinearMap.compL ℝ ℂ (ℂ × E) ℂ).flip
      (ContinuousLinearMap.inl ℝ ℂ E)))

private theorem spacePart_apply (L : (ℂ × E) →L[ℝ] ℂ) (v : E) :
    spacePart L v = (L (0, v) + Complex.I * L (0, Complex.I • v)) / 2 :=
  barPart_apply (L.comp (ContinuousLinearMap.inr ℝ ℂ E)) v

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem timePart_apply (L : (ℂ × E) →L[ℝ] ℂ) :
    timePart L = (L (1, 0) + Complex.I * L (Complex.I, 0)) / 2 := by
  change barPart (L.comp (ContinuousLinearMap.inl ℝ ℂ E)) 1 = _
  rw [barPart_apply, smul_eq_mul, mul_one]
  rfl

variable {f : ℂ × E → ℂ} {z : ℂ × E} {t : ℂ} {x : E}

private theorem spacePart_eq (hf : DifferentiableAt ℝ f z) :
    orbitBarSpace f z = spacePart (fderiv ℝ f z) := by
  rcases z with ⟨t, x⟩
  have h := hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  exact congrArg barPart h.fderiv

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem timePart_eq (hf : DifferentiableAt ℝ f z) :
    orbitBarTime f z = timePart (fderiv ℝ f z) := by
  rcases z with ⟨t, x⟩
  have h := hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
  exact congrArg (fun L => barPart L 1) h.fderiv

theorem orbitBarSpace_smooth (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (orbitBarSpace f) z := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  apply (spacePart.contDiff.contDiffAt.comp z h).congr_of_eventuallyEq
  exact ((hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono fun _ hy =>
    spacePart_eq hy.differentiableAt_one

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem orbitBarTime_smooth (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (orbitBarTime f) z := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  apply (timePart.contDiff.contDiffAt.comp z h).congr_of_eventuallyEq
  exact ((hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono fun _ hy =>
    timePart_eq hy.differentiableAt_one

private theorem mixed_symmetry
    (H : (ℂ × E) →L[ℝ] (ℂ × E) →L[ℝ] ℂ) (hs : ∀ v w, H v w = H w v) :
    (2 : ℝ)⁻¹ • (spacePart (H (1, 0)) + Complex.I • spacePart (H (Complex.I, 0))) =
      barPart (timePart.comp (H.comp (ContinuousLinearMap.inr ℝ ℂ E))) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, add_apply, spacePart_apply, barPart_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, timePart_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul]
  rw [hs (0, v) (1, 0), hs (0, v) (Complex.I, 0),
    hs (0, Complex.I • v) (1, 0), hs (0, Complex.I • v) (Complex.I, 0)]
  ring

/-- The antilinear time differential of the spatial covector is the
antilinear spatial differential of the time coefficient. -/
theorem orbit_mixed_derivative (hf : ContDiffAt ℝ 2 f (t, x)) :
    (2 : ℝ)⁻¹ • (fderiv ℝ (fun s => orbitBarSpace f (s, x)) t 1 +
      Complex.I • fderiv ℝ (fun s => orbitBarSpace f (s, x)) t Complex.I) =
      barPart (fderiv ℝ (fun y => orbitBarTime f (t, y)) x) := by
  let H := fderiv ℝ (fderiv ℝ f) (t, x)
  have hd := (hf.fderiv_right (m := 1) (le_refl 2)).differentiableAt_one.hasFDerivAt
  have hnear : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  have h₁ := hasFDerivAt_prodMk_left (𝕜 := ℝ) t x
  have h₂ := hasFDerivAt_prodMk_right (𝕜 := ℝ) t x
  have ht : HasFDerivAt (fun s => orbitBarSpace f (s, x))
      (spacePart.comp (H.comp (ContinuousLinearMap.inl ℝ ℂ E))) t := by
    apply (spacePart.hasFDerivAt.comp t (hd.comp t h₁)).congr_of_eventuallyEq
    exact (h₁.continuousAt.eventually hnear).mono fun _ h => spacePart_eq h
  have hx : HasFDerivAt (fun y => orbitBarTime f (t, y))
      (timePart.comp (H.comp (ContinuousLinearMap.inr ℝ ℂ E))) x := by
    apply (timePart.hasFDerivAt.comp x (hd.comp x h₂)).congr_of_eventuallyEq
    exact (h₂.continuousAt.eventually hnear).mono fun _ h => timePart_eq h
  rw [ht.fderiv, hx.fderiv]
  exact mixed_symmetry H (hf.isSymmSndFDerivAt (by simp)).eq

/-- The two representatives only need to be valid on the two slices
through the point where the identity is evaluated. -/
theorem orbit_mixed_derivative_of_slices (hf : ContDiffAt ℝ 2 f (t, x))
    {ξ : ℂ → E →L[ℝ] ℂ} {b : E → ℂ}
    (hξ : ξ =ᶠ[𝓝 t] fun s => orbitBarSpace f (s, x))
    (hb : b =ᶠ[𝓝 x] fun y => orbitBarTime f (t, y)) :
    (2 : ℝ)⁻¹ • (fderiv ℝ ξ t 1 + Complex.I • fderiv ℝ ξ t Complex.I) =
      barPart (fderiv ℝ b x) := by
  rw [hξ.fderiv_eq, hb.fderiv_eq]
  exact orbit_mixed_derivative hf

theorem orbit_mixed_derivative_of_eventuallyEq (hf : ContDiffAt ℝ 2 f (t, x))
    {ξ : ℂ × E → E →L[ℝ] ℂ} {b : ℂ × E → ℂ}
    (hξ : ξ =ᶠ[𝓝 (t, x)] orbitBarSpace f) (hb : b =ᶠ[𝓝 (t, x)] orbitBarTime f) :
    (2 : ℝ)⁻¹ • (fderiv ℝ (fun s => ξ (s, x)) t 1 +
      Complex.I • fderiv ℝ (fun s => ξ (s, x)) t Complex.I) =
      barPart (fderiv ℝ (fun y => b (t, y)) x) := by
  apply orbit_mixed_derivative_of_slices hf
  · exact (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).continuousAt.eventually hξ
  · exact (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).continuousAt.eventually hb

end NonlinearBKNMorphism.ProjectiveMonodromy
