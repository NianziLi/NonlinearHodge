import ComplexFiberBundle.Geometry.HodgeVariation.InversePrincipalExponential

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {J K : E →L[ℝ] E} {φ θ : E →L[ℝ] Z}

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {b : B}
    {k j : B → E →L[ℝ] E} {ψ₁ α : B → E →L[ℝ] Z}

theorem smooth_factor (hj : ContDiffAt ℝ ∞ j b) (hk : ContDiffAt ℝ ∞ k b) :
    ContDiffAt ℝ ∞ (fun t => factor (j t) (k t)) b :=
  ((contDiffAt_const (c := (1 : E →L[ℝ] E))).sub (hk.mul hj)).const_smul _

theorem smooth_logForm (hj : ContDiffAt ℝ ∞ j b) (hk : ContDiffAt ℝ ∞ k b)
    (ha : ContDiffAt ℝ ∞ α b) (hw : ContDiffAt ℝ ∞ ψ₁ b) :
    ContDiffAt ℝ ∞ (fun t => logForm (j t) (k t) (α t) (ψ₁ t)) b :=
  (hw.clm_comp (smooth_factor hj hk)).sub ha

variable [CompleteSpace E]

theorem smooth_inv (hj : ContDiffAt ℝ ∞ j b) (hk : ContDiffAt ℝ ∞ k b)
    (hu : IsUnit (factor (j b) (k b))) :
    ContDiffAt ℝ ∞ (fun t => Ring.inverse (factor (j t) (k t))) b := by
  have hd : ContDiffAt ℝ ∞ Ring.inverse (factor (j b) (k b)) := by
    obtain ⟨u,he⟩ := hu
    rw [← he]
    exact contDiffAt_ringInverse ℝ u
  exact hd.comp (f := fun t => factor (j t) (k t)) b (smooth_factor hj hk)

theorem smooth_logJ (hj : ContDiffAt ℝ ∞ j b) (hk : ContDiffAt ℝ ∞ k b)
    (hu : IsUnit (factor (j b) (k b))) :
    ContDiffAt ℝ ∞ (fun t => logJ (j t) (k t)) b :=
  (smooth_inv hj hk hu).mul (hk.sub hj)

theorem log_derivative (hk : ContDiffAt ℝ ∞ k b) (hw : ContDiffAt ℝ ∞ ψ₁ b)
    (hj : ∀ u, k b (k b u) = -u) (u : E) (v : B) :
    fderiv ℝ (fun t => logJ (k b) (k t) u) b v = fderiv ℝ k b v u ∧
    fderiv ℝ (fun t => logForm (k b) (k t) (ψ₁ b) (ψ₁ t) u) b v =
      fderiv ℝ ψ₁ b v u - (2 : ℝ)⁻¹ • ψ₁ b (fderiv ℝ k b v (k b u)) := by
  have hu : IsUnit (factor (k b) (k b)) := by rw [factor_center hj];exact isUnit_one
  have hi := smooth_inv (contDiffAt_const (c := k b)) hk hu
  have d := (hk.differentiableAt (by simp)).hasFDerivAt
  have hval := factor_center hj
  constructor
  · have d₁ := ((hi.differentiableAt (by simp)).hasFDerivAt).clm_apply
      ((d.clm_apply (hasFDerivAt_const u b)).sub_const (k b u))
    change fderiv ℝ (fun t => Ring.inverse (factor (k b) (k t)) (k t u - k b u)) b v = _
    rw [d₁.fderiv]
    simp [hval]
  · have d₂ := ((d.clm_apply (hasFDerivAt_const (k b u) b)).const_sub u).const_smul ((2 : ℝ)⁻¹)
    have d₃ := (((hw.differentiableAt (by simp)).hasFDerivAt).clm_apply d₂).sub_const (ψ₁ b u)
    change fderiv ℝ (fun t => ψ₁ t ((2 : ℝ)⁻¹ • (u - k t (k b u))) - ψ₁ b u) b v = _
    erw [d₃.fderiv]
    have h₀ : (2 : ℝ)⁻¹ • (u - k b (k b u)) = u := by
      rw [hj]
      module
    simp [h₀]
    abel

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
end
