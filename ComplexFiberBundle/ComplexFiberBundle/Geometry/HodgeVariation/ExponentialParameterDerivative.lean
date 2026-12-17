import ComplexFiberBundle.Geometry.HodgeVariation.InversePrincipalExponential
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E Z T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup T] [NormedSpace ℂ T]
  {J : E →L[ℝ] E} {φ : E →L[ℝ] Z}
  {M : T → E →L[ℝ] E} {ψ : T → E →L[ℝ] Z} {t : T}

private theorem eval_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : T → E →L[ℝ] F} (dA : DifferentiableAt ℝ A t) (v : T) (u : E) :
    fderiv ℝ (fun y => A y u) t v = fderiv ℝ A t v u := by
  rw [fderiv_clm_apply dA (differentiableAt_const u)]
  simp

private theorem product_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : T → E →L[ℝ] F} {B : T → E →L[ℝ] E}
    (dA : DifferentiableAt ℝ A t) (dB : DifferentiableAt ℝ B t) (v : T) (u : E) :
    fderiv ℝ (fun y => A y (B y u)) t v =
      A t (fderiv ℝ B t v u) + fderiv ℝ A t v (B t u) := by
  rw [fderiv_clm_apply dA (dB.clm_apply (differentiableAt_const u))]
  change A t (fderiv ℝ (fun y => B y u) t v) + _ = _
  rw [eval_deriv dB]
  rfl

private theorem anti_deriv (dM : DifferentiableAt ℝ M t)
    (hm : ∀ᶠ y in 𝓝 t, ∀ u, M y (J u) = -J (M y u)) (v : T) (u : E) :
    fderiv ℝ M t v (J u) = -J (fderiv ℝ M t v u) := by
  have he : (fun y => M y (J u)) =ᶠ[𝓝 t] (fun y => -J (M y u)) :=
    hm.mono fun _ h => h u
  rw [← eval_deriv dM, he.fderiv_eq]
  change fderiv ℝ (fun y => (-J) (M y u)) t v = _
  rw [product_deriv (differentiableAt_const (-J)) dM]
  simp

private theorem plus_deriv (dM : DifferentiableAt ℝ M t) (v : T) (u : E) :
    fderiv ℝ (fun y => plus J (M y)) t v u = (2 : ℝ)⁻¹ • J (fderiv ℝ M t v u) := by
  unfold plus
  rw [fderiv_const_add]
  erw [fderiv_const_smul (dM.const_mul J) ((2 : ℝ)⁻¹), fderiv_const_mul dM]
  rfl

private theorem expJ_apply {m : E →L[ℝ] E} (hu : IsUnit (plus J m)) (u : E) :
    expJ J m (plus J m u) = plus J m (J u) := by
  change (expJ J m * plus J m) u = (plus J m * J) u
  rw [expJ, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

private theorem plus_surj {m : E →L[ℝ] E} (hu : IsUnit (plus J m)) :
    Function.Surjective (plus J m) := by
  intro u
  refine ⟨Ring.inverse (plus J m) u, ?_⟩
  change (plus J m * Ring.inverse (plus J m)) u = u
  rw [Ring.mul_inverse_cancel _ hu]
  rfl

/-- Parameter Cauchy–Riemann identity for the Cayley chart of complex structures.
The complex structure in the output is the moving one. -/
theorem expJ_deriv [CompleteSpace E] (hJ : ∀ u, J (J u) = -u)
    (hu : IsUnit (plus J (M t))) (dM : DifferentiableAt ℝ M t)
    (hm : ∀ᶠ y in 𝓝 t, ∀ u, M y (J u) = -J (M y u))
    (hi : ∀ v u, fderiv ℝ M t (Complex.I • v) u = J (fderiv ℝ M t v u))
    (v : T) (u : E) :
    fderiv ℝ (fun y => expJ J (M y)) t (Complex.I • v) u =
      expJ J (M t) (fderiv ℝ (fun y => expJ J (M y)) t v u) := by
  let A := fun y => plus J (M y)
  let K := fun y => expJ J (M y)
  have dA : DifferentiableAt ℝ A t := by
    unfold A plus
    exact ((dM.const_mul J).const_smul ((2 : ℝ)⁻¹)).const_add _
  have du : DifferentiableAt ℝ Ring.inverse (A t) := by
    exact (contDiffAt_ringInverse (n := 1) ℝ hu.unit).differentiableAt one_ne_zero
  have dK : DifferentiableAt ℝ K t := (dA.mul_const J).mul (du.comp t dA)
  have hs (w : E) : K t (K t w) = -w := by
    obtain ⟨w,rfl⟩ := plus_surj hu w
    unfold K
    rw [expJ_apply hu, expJ_apply hu, hJ, map_neg]
  have ha (x : E) : fderiv ℝ A t (Complex.I • v) x = -fderiv ℝ A t v (J x) := by
    unfold A
    rw [plus_deriv dM, plus_deriv dM, hi, anti_deriv dM hm, map_neg, smul_neg, neg_neg]
  have hk (w : T) (x : E) : fderiv ℝ K t w (A t x) =
      fderiv ℝ A t w (J x) - K t (fderiv ℝ A t w x) := by
    have he : (fun y => K y (A y x)) =ᶠ[𝓝 t] (fun y => A y (J x)) := by
      filter_upwards [dA.continuousAt (Units.isOpen.mem_nhds hu)] with y hy
      exact expJ_apply hy _
    have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) w
    rw [product_deriv dK dA, eval_deriv dA] at h
    rw [← h, add_sub_cancel_left]
  obtain ⟨x,rfl⟩ := plus_surj hu u
  change fderiv ℝ K t (Complex.I • v) (A t x) = K t (fderiv ℝ K t v (A t x))
  rw [hk, hk, ha, ha, hJ, map_neg, neg_neg, map_neg, map_sub, hs]
  abel

/-- The transformed Higgs one-form obeys the ordinary parameter
Cauchy–Riemann identity on each fixed real tangent vector. -/
theorem expForm_deriv (dM : DifferentiableAt ℝ M t) (dψ : DifferentiableAt ℝ ψ t)
    (hi : ∀ v u, fderiv ℝ M t (Complex.I • v) u = J (fderiv ℝ M t v u))
    (hp : ∀ v u, fderiv ℝ ψ t (Complex.I • v) u = Complex.I • fderiv ℝ ψ t v u)
    (ht : ∀ u, (φ + ψ t) (J u) = Complex.I • (φ + ψ t) u)
    (v : T) (u : E) :
    fderiv ℝ (fun y => expForm J (M y) φ (ψ y)) t (Complex.I • v) u =
      Complex.I • fderiv ℝ (fun y => expForm J (M y) φ (ψ y)) t v u := by
  let B := fun y => minus J (M y)
  let F := fun y => φ + ψ y
  have dB : DifferentiableAt ℝ B t := by
    unfold B minus
    exact ((dM.const_mul J).const_smul ((2 : ℝ)⁻¹)).const_sub _
  have dF : DifferentiableAt ℝ F t := dψ.const_add φ
  have hB (w : T) : fderiv ℝ B t w u = -((2 : ℝ)⁻¹ • J (fderiv ℝ M t w u)) := by
    unfold B minus
    rw [fderiv_const_sub]
    erw [fderiv_const_smul (dM.const_mul J) ((2 : ℝ)⁻¹), fderiv_const_mul dM]
    rfl
  have he (w : T) : fderiv ℝ (fun y => expForm J (M y) φ (ψ y)) t w u =
      (φ + ψ t) (-((2 : ℝ)⁻¹ • J (fderiv ℝ M t w u))) + fderiv ℝ ψ t w (B t u) := by
    change fderiv ℝ (fun y => (F y).comp (B y)) t w u = _
    rw [← eval_deriv (dF.clm_comp dB)]
    change fderiv ℝ (fun y => F y (B y u)) t w = _
    rw [product_deriv dF dB, hB]
    unfold F
    rw [fderiv_const_add]
  rw [he, he, hi, hp, map_neg, map_neg, map_smul, map_smul, ht, smul_add,
    smul_neg, smul_comm Complex.I ((2 : ℝ)⁻¹)]

/-- Both parameter identities hold at any point of the exponential chart
where the coordinate derivative respects multiplication by i. -/
theorem parameter_derivatives [CompleteSpace E] (hJ : ∀ u, J (J u) = -u)
    (hu : IsUnit (plus J (M t)))
    (dM : DifferentiableAt ℝ M t) (dψ : DifferentiableAt ℝ ψ t)
    (hm : ∀ᶠ y in 𝓝 t, ∀ u, M y (J u) = -J (M y u))
    (ht : ∀ u, (φ + ψ t) (J u) = Complex.I • (φ + ψ t) u)
    (hi : ∀ v u, fderiv ℝ M t (Complex.I • v) u = J (fderiv ℝ M t v u))
    (hp : ∀ v u, fderiv ℝ ψ t (Complex.I • v) u = Complex.I • fderiv ℝ ψ t v u) :
    (∀ v u, fderiv ℝ (fun y => expJ J (M y)) t (Complex.I • v) u =
      expJ J (M t) (fderiv ℝ (fun y => expJ J (M y)) t v u)) ∧
    (∀ v u, fderiv ℝ (fun y => expForm J (M y) φ (ψ y)) t (Complex.I • v) u =
      Complex.I • fderiv ℝ (fun y => expForm J (M y) φ (ψ y)) t v u) :=
  ⟨expJ_deriv hJ hu dM hm hi, expForm_deriv dM dψ hi hp ht⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
end
