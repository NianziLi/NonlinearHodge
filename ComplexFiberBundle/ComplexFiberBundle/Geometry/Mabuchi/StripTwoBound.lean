import ComplexFiberBundle.Geometry.Mabuchi.StripAxisBound
import ComplexFiberBundle.Geometry.Mabuchi.StripSlope

noncomputable section
open Filter Set Topology Real
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {M K P T : ℝ}

/-- Scale the two covectors together, keeping the original comparison
constant in the constraint on K. -/
theorem variationAxis_rescaled (hM : 1 ≤ M) (hK : 10*M^2 ≤ K) (hp : 0 < P) (ht : 0 < T)
    {A B : SpaceTime n →L[ℝ] ℝ} (hA : ‖A‖ ≤ T) (hB : ‖B‖ ≤ T) (r s : ℝ) (w : Coord n) :
    ‖variationAxis K P 2 A B ((r,w),-s)‖ ≤ 6*K*T*(|r|+|s|+‖w‖) := by
  have hm : 0 < M := by linarith
  let a := M/T
  have ha : 0 < a := div_pos hm ht
  have hb (U : SpaceTime n →L[ℝ] ℝ) (hu : ‖U‖ ≤ T) : ‖a • U‖ ≤ M := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left hu ha.le).trans_eq (div_mul_cancel₀ _ ht.ne')
  have he : variationAxis K P 2 (a • A) (a • B) ((r,w),-s) =
      (a : ℂ) * variationAxis K P 2 A B ((r,w),-s) := by
    simp only [variationAxis,axisLinear_apply,smul_apply,add_apply,smul_eq_mul,
      Complex.ofReal_mul,Complex.ofReal_add]
    ring
  have hv := variationAxis_bound hM hK hp (hb A hA) (hb B hB) r s w
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at hv
  apply (mul_le_mul_iff_right₀ ha).mp
  exact hv.trans_eq (by unfold a; field_simp)

/-- The axis determined by a lower contact of the implicit weight
satisfies the strict two-shift estimate with an explicit size threshold. -/
theorem strip_two_bound {A : Coord n → Bilinear n} {x d : SpaceTime n}
    {f g B U : SpaceTime n → ℝ}
    (hM : 1 ≤ M) (hK : 10*M^2 ≤ K)
    (hf : ContDiffAt ℝ ∞ f (x+d)) (hg : ContDiffAt ℝ ∞ g (x-d))
    (hB : ContDiffAt ℝ ∞ B x) (hB' : ‖fderiv ℝ B x‖ ≤ M)
    (hm : IsLocalMax (fun q =>
      weightRoot K (exp (B q)) (pairedValue (1/2) (1/2) f g q d) - U q) x)
    (hU : ∀ᶠ q in 𝓝 x, U q - U x ≤ M * ‖q - x‖)
    (he : P = exp (B x + K * weightRoot K (exp (B x)) (pairedValue (1/2) (1/2) f g x d)))
    (hp : P ≤ M)
    (hP : 10*M*(6*K*((1+K*M)*M+M^2))^2*‖d.2‖^2 ≤ P)
    (hA : ∀ w k, A (x.2+d.2) (w+k) (Complex.I • (w+k)) +
      A (x.2-d.2) (w-k) (Complex.I • (w-k)) ≤
      2*A x.2 w (Complex.I • w) + M*(‖d.2‖^2*‖w‖^2+‖k‖^2))
    (hpos : ∀ w, ‖w‖^2 ≤ M*A x.2 w (Complex.I • w)) :
    ∀ (r s : ℝ) (w : Coord n), r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0 →
      let ℓ := variationAxis K P 2 (slopePair (1/2) (1/2) f g x d)
        (fderiv ℝ B x) ((r,w),-s)
      A (x.2+d.2) (w+ℓ • d.2) (Complex.I • (w+ℓ • d.2)) +
        A (x.2-d.2) (w-ℓ • d.2) (Complex.I • (w-ℓ • d.2)) +
        P*(M*‖w‖^2 - 2*(r^2+s^2)) < 2*(1+K*P)*A x.2 w (Complex.I • w) := by
  have hm₀ : 0 < M := by linarith
  have hp₀ : 0 < P := he.symm ▸ exp_pos _
  have hk₁ : 1 ≤ K := by nlinarith [sq_nonneg (M-1)]
  have hk : 0 < K := by linarith
  let T := (1+K*M)*M+M^2
  have ht : M ≤ T := by
    unfold T
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left hm₀.le
      (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)
  have ht₀ := hm₀.trans_le ht
  have hr : 1 ≤ 6*K*T :=
    one_le_mul_of_one_le_of_one_le (by linarith) (hM.trans ht)
  have hs : ‖slopePair (1/2) (1/2) f g x d‖ ≤ T := by
    have ha := slopePair_norm hk hf hg hB hm hU
    dsimp only at ha
    rw [← he] at ha
    refine ha.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left hp hk.le) _) hm₀.le
    · rw [sq]
      exact mul_le_mul hp hB' (norm_nonneg _) hm₀.le
  intro r s w hne
  exact strip_axis_strict hM hK hr hp₀ hP hA hpos hne
    (variationAxis_rescaled hM hK hp₀ ht₀ hs (hB'.trans ht) r s w)

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
