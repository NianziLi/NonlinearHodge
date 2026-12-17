import ComplexFiberBundle.Geometry.Mabuchi.StripLineJets

noncomputable section
open Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E} {F G B : E → ℝ} {ℓ : E →L[ℝ] ℂ} {p K : ℝ} {v w : E}

/-- In a direction where the linear contributions cancel, the implicit
function has the same first derivative as F. Its second derivative has no
square of a first derivative from the exponential. -/
theorem strip_implicit_direction (hF : ContDiffAt ℝ 2 F c) (hG : ContDiffAt ℝ 2 G c)
    (hB : ContDiffAt ℝ 2 B c) (hK : 0 ≤ K)
    (he : ∀ᶠ x in 𝓝 c, G x + Real.exp (B x + p * Real.log ‖1 + ℓ (x-c)‖ + K * G x) = F x)
    (hv : fderiv ℝ B c v + p * (ℓ v).re + K * fderiv ℝ F c v = 0) :
    fderiv ℝ G c v = fderiv ℝ F c v ∧
    (1 + K * Real.exp (B c + K * G c)) * fderiv ℝ (fderiv ℝ G) c v v =
      fderiv ℝ (fderiv ℝ F) c v v - Real.exp (B c + K * G c) *
        (fderiv ℝ (fderiv ℝ B) c v v + p * (-(ℓ v ^ 2)).re) := by
  have hj := LineJet.along hG v
  have hk := ((LineJet.along hB v).add ((LineJet.log_affine (ℓ v)).const_mul p)).add
    (hj.const_mul K)
  have ht : Tendsto (fun t : ℝ => c + t • v) (𝓝 0) (𝓝 c) := by
    have hc : Continuous (fun t : ℝ => c + t • v) := by fun_prop
    simpa using hc.tendsto 0
  have hu : (fun t : ℝ => G (c+t • v) + Real.exp
      (B (c+t • v) + p * Real.log ‖1 + (t : ℂ) * ℓ v‖ + K * G (c+t • v))) =ᶠ[𝓝 0]
      (fun t => F (c+t • v)) := by
    filter_upwards [ht.eventually he] with t h
    simpa only [add_sub_cancel_left,map_smul,Complex.real_smul] using h
  obtain ⟨h₁,h₂⟩ := (hj.add hk.exp).unique (LineJet.along hF v) hu
  simp only [zero_smul,add_zero,Complex.ofReal_zero,zero_mul,norm_one,Real.log_one,
    mul_zero,div_one] at h₁ h₂
  have hpos : 0 < 1 + K * Real.exp (B c + K * G c) := by positivity
  have hgf : fderiv ℝ G c v = fderiv ℝ F c v := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show (1 + K * Real.exp (B c + K * G c)) *
        (fderiv ℝ G c v - fderiv ℝ F c v) = 0 from ?_)).resolve_left hpos.ne'
    linear_combination h₁ - Real.exp (B c + K * G c) * hv
  refine ⟨hgf,?_⟩
  rw [hgf,hv] at h₂
  linear_combination h₂

/-- The two logarithmic second derivatives cancel in a complex pair of
directions. The remaining trace recovers the implicit Hessian exactly. -/
theorem strip_implicit_trace (hF : ContDiffAt ℝ 2 F c) (hG : ContDiffAt ℝ 2 G c)
    (hB : ContDiffAt ℝ 2 B c) (hK : 0 ≤ K)
    (he : ∀ᶠ x in 𝓝 c, G x + Real.exp (B x + p * Real.log ‖1 + ℓ (x-c)‖ + K * G x) = F x)
    (hw : ℓ w = Complex.I * ℓ v)
    (hv₀ : fderiv ℝ B c v + p * (ℓ v).re + K * fderiv ℝ F c v = 0)
    (hw₀ : fderiv ℝ B c w + p * (ℓ w).re + K * fderiv ℝ F c w = 0) :
    (1 + K * Real.exp (B c + K * G c)) *
      (fderiv ℝ (fderiv ℝ G) c v v + fderiv ℝ (fderiv ℝ G) c w w) =
      (fderiv ℝ (fderiv ℝ F) c v v + fderiv ℝ (fderiv ℝ F) c w w) -
        Real.exp (B c + K * G c) *
        (fderiv ℝ (fderiv ℝ B) c v v + fderiv ℝ (fderiv ℝ B) c w w) := by
  have hv' := (strip_implicit_direction hF hG hB hK he hv₀).2
  have hw' := (strip_implicit_direction hF hG hB hK he hw₀).2
  rw [hw,mul_pow,Complex.I_sq,neg_one_mul,neg_neg] at hw'
  rw [Complex.neg_re] at hv'
  linear_combination hv' + hw'

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
