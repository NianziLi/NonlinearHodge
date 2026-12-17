import ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

private def diffLinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E →L[ℝ] E) : E →L[ℝ] E := x - y

/-- Write the unscaled real ddᶜ as a fixed linear operator on the Hessian. -/
private def skewHessian (n : ℕ) : Bilinear n →L[ℝ] Bilinear n :=
  let F : Bilinear n →L[ℝ] Bilinear n :=
    (ContinuousLinearMap.flipₗᵢ ℝ (Coord n) (Coord n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  diffLinear (E := Bilinear n) (F.comp (metricOf n)) (metricOf n)

private lemma delta_as_hessian (f : Coord n → ℝ) :
    delta f = skewHessian n ∘ fderiv ℝ (fderiv ℝ f) := rfl

theorem delta_smooth_at {f : Coord n → ℝ} {z : Coord n} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (delta f) z := by
  rw [delta_as_hessian]
  have h : ContDiff ℝ ∞ (skewHessian n) := ContinuousLinearMap.contDiff _
  exact h.contDiffAt.comp z
    ((hf.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp))

theorem delta_invariant {f : Coord n → ℝ} {z : Coord n} (hf : ContDiffAt ℝ ∞ f z)
    (a b : Coord n) : delta f z (Complex.I • a) (Complex.I • b) = delta f z a b := by
  rw [delta_apply, delta_apply]
  simp only [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  have h := hf.isSymmSndFDerivAt (by simp)
  rw [h (Complex.I • b) a, h (Complex.I • a) b]
  ring

/-- Closedness follows from symmetry of the second differential of df. -/
theorem delta_cyclic {f : Coord n → ℝ} {z : Coord n} (hf : ContDiffAt ℝ ∞ f z)
    (a b c : Coord n) :
    fderiv ℝ (delta f) z a b c + fderiv ℝ (delta f) z b c a +
      fderiv ℝ (delta f) z c a b = 0 := by
  have h₁ := hf.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have h₂ := h₁.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  let T := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z
  have ht (x y : Coord n) : T x y = T y x := h₁.isSymmSndFDerivAt (by simp) x y
  have hD : fderiv ℝ (delta f) z = (skewHessian n).comp T := by
    rw [delta_as_hessian]
    have hs : HasFDerivAt (skewHessian n) (skewHessian n) (fderiv ℝ (fderiv ℝ f) z) :=
      ContinuousLinearMap.hasFDerivAt _
    exact (hs.comp z (h₂.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hD]
  change (T a c (Complex.I • b) - T a b (Complex.I • c)) +
    (T b a (Complex.I • c) - T b c (Complex.I • a)) +
    (T c b (Complex.I • a) - T c a (Complex.I • b)) = 0
  rw [ht b a,ht c b,ht c a]
  ring

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
