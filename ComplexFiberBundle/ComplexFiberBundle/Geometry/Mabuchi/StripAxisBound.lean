import ComplexFiberBundle.Geometry.Mabuchi.ShiftDerivatives

noncomputable section
open Filter Set Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable {n : ℕ} {K M R P r s : ℝ} {w z h : Coord n}

/-- Bound the complex linear axis defining the two compensating shifts. -/
theorem variationAxis_bound (hM : 1 ≤ M) (hK : 10*M^2 ≤ K) (hP : 0 < P)
    {A B : SpaceTime n →L[ℝ] ℝ} (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (r s : ℝ) (w : Coord n) :
    ‖variationAxis K P 2 A B ((r,w),-s)‖ ≤ 6*K*M*(|r|+|s|+‖w‖) := by
  have hK' : 1 ≤ K := by nlinarith [sq_nonneg (M-1)]
  have hMk : M ≤ K*M := le_mul_of_one_le_left (by linarith) hK'
  let L := (-(2*(1+K*P))⁻¹) • (B + K • A)
  have hL : ‖L‖ ≤ 2*K*M := by
    have he : ‖-(2*(1+K*P))⁻¹‖ ≤ 1 := by
      rw [norm_neg,norm_inv,Real.norm_eq_abs]
      apply inv_le_one_of_one_le₀
      apply le_trans _ (le_abs_self _)
      linarith only [mul_nonneg (by linarith : 0 ≤ K) hP.le]
    unfold L
    rw [norm_smul]
    calc
      _ ≤ 1 * ‖B + K • A‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
      _ ≤ 2*K*M := by
        rw [one_mul]
        apply le_trans (norm_add_le _ _)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ K)]
        linarith only [hB,mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ K),hMk]
  have hm : 0 ≤ K*M := by linarith
  have hn (u : SpaceTime n) (hu : ‖u‖ ≤ |r|+|s|+‖w‖) :
      ‖L u‖ ≤ 2*K*M*(|r|+|s|+‖w‖) := (L.le_opNorm u).trans
    (mul_le_mul hL hu (norm_nonneg _) (by linarith))
  have h₁ := hn (r,w) (by
    rw [Prod.norm_mk,Real.norm_eq_abs,max_le_iff]
    constructor <;> linarith [norm_nonneg w,abs_nonneg r,abs_nonneg s])
  have h₂ := hn (s,Complex.I • w) (by
    rw [Prod.norm_mk,Real.norm_eq_abs,norm_smul,Complex.norm_I,one_mul,max_le_iff]
    constructor <;> linarith [norm_nonneg w,abs_nonneg r,abs_nonneg s])
  change ‖axisLinear L ((r,w),-s)‖ ≤ _
  rw [axisLinear_apply,neg_neg]
  apply le_trans (norm_sub_le _ _)
  rw [Complex.norm_real,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
  dsimp only
  linarith only [h₁,h₂,mul_nonneg hm (by positivity : 0 ≤ |r|+|s|+‖w‖)]

private theorem axis_cost (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hP : 10*M*R^2*‖h‖^2 ≤ P) {ℓ : ℂ} (hl : ‖ℓ‖ ≤ R*(|r|+|s|+‖w‖)) :
    M*(‖h‖^2*‖w‖^2+‖ℓ • h‖^2) ≤ P*(r^2+s^2+‖w‖^2) := by
  let S := r^2+s^2+‖w‖^2
  have hS : 0 ≤ S := by unfold S; positivity
  have h₀ : (|r|+|s|+‖w‖)^2 ≤ 3*S := by
    unfold S
    nlinarith only [sq_nonneg (|r|-|s|),sq_nonneg (|r|-‖w‖),sq_nonneg (|s|-‖w‖),
      sq_abs r,sq_abs s]
  have h₁ : ‖ℓ‖^2 ≤ R^2 * (3*S) := by
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) hl 2) ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)
  have h₂ : ‖w‖^2 ≤ R^2*S := by
    have he : ‖w‖^2 ≤ S := by unfold S; linarith only [sq_nonneg r,sq_nonneg s]
    exact he.trans (le_mul_of_one_le_left hS (one_le_pow₀ hR))
  have hm : 0 ≤ M := by linarith
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (mul_nonneg hm (sq_nonneg ‖h‖))
  have h₄ := mul_le_mul_of_nonneg_right hP hS
  have h₅ : 0 ≤ M*R^2*‖h‖^2*S := by positivity
  rw [norm_smul,mul_pow]
  change _ ≤ P*S
  linarith only [h₃,h₄,h₅]

/-- The weight absorbs both the variation of the background form and
the spatial error from the holomorphic change of axis. -/
theorem strip_axis_strict {A : Coord n → Bilinear n}
    (hM : 1 ≤ M) (hK : 10*M^2 ≤ K) (hR : 1 ≤ R) (hp : 0 < P)
    (hP : 10*M*R^2*‖h‖^2 ≤ P)
    (hA : ∀ w k, A (z+h) (w+k) (Complex.I • (w+k)) + A (z-h) (w-k) (Complex.I • (w-k)) ≤
      2*A z w (Complex.I • w) + M*(‖h‖^2*‖w‖^2+‖k‖^2))
    (hpos : ∀ w, ‖w‖^2 ≤ M*A z w (Complex.I • w))
    (hne : r ≠ 0 ∨ s ≠ 0 ∨ w ≠ 0) {ℓ : ℂ} (hl : ‖ℓ‖ ≤ R*(|r|+|s|+‖w‖)) :
    A (z+h) (w+ℓ • h) (Complex.I • (w+ℓ • h)) +
      A (z-h) (w-ℓ • h) (Complex.I • (w-ℓ • h)) +
      P*(M*‖w‖^2 - 2*(r^2+s^2)) < 2*(1+K*P)*A z w (Complex.I • w) := by
  have hm : 0 < M := by linarith
  have h₀ : 0 ≤ A z w (Complex.I • w) := by
    by_contra! hc
    linarith only [mul_neg_of_pos_of_neg hm hc,hpos w,sq_nonneg ‖w‖]
  have hs : 0 < P*(r^2+s^2+‖w‖^2) := by
    apply mul_pos hp
    rcases hne with hr|hs|hw
    · linarith only [sq_pos_of_ne_zero hr,sq_nonneg s,sq_nonneg ‖w‖]
    · linarith only [sq_nonneg r,sq_pos_of_ne_zero hs,sq_nonneg ‖w‖]
    · linarith only [sq_nonneg r,sq_nonneg s,sq_pos_of_pos (norm_pos_iff.mpr hw)]
  have h₁ := mul_le_mul_of_nonneg_right hK (mul_nonneg hp.le h₀)
  have h₂ := mul_le_mul_of_nonneg_left (hpos w) (mul_nonneg hm.le hp.le)
  have h₃ := mul_le_mul_of_nonneg_right hM (mul_nonneg hp.le (sq_nonneg ‖w‖))
  have h₄ : 0 ≤ M*P*‖w‖^2 := by positivity
  linarith only [hA w (ℓ • h),axis_cost hM hR hP hl,h₁,h₂,h₃,h₄,hs]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
