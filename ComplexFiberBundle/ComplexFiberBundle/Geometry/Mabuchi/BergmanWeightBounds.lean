import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeight
import ComplexFiberBundle.Geometry.Mabuchi.BergmanRadial

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {R M ε : ℝ} {N : ℕ} {F G : Coord n → ℝ} {w : Coord n}

/-- A single threshold works for all charts and centers with the same
bound for the absolute value of the local potential. -/
theorem cutoff_threshold (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ M + 1 ≤ (N:ℝ)^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (M + 1)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop k] with N hN h
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₂ : (k:ℝ) ≤ N := by exact_mod_cast h
  exact ⟨hN,hk.le.trans (h₂.trans (by nlinarith))⟩

theorem cutoff_outside (hR : 1 ≤ R) (hN : 1 ≤ N) (hM : M + 1 ≤ (N:ℝ)^2)
    (hF : ∀ z ∈ closedBall 0 (R+2), |F z| ≤ M) (hw : R + 1 ≤ ‖w‖) :
    cutoff R N F w = (N:ℝ)^4 * (radiusSq w-R^2) := by
  by_cases hc : ‖w‖ ≤ R + 2
  · have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
    have h₂ : (1:ℝ) ≤ (N:ℝ)^2 := by nlinarith
    have hu := (le_abs_self _).trans (hF w (by simpa only [mem_closedBall,dist_zero_right] using hc))
    have hr : 1 ≤ radiusSq w - R^2 := by
      have hr' := pow_le_pow_left₀ (show 0 ≤ R + 1 by linarith) hw 2
      nlinarith [norm_sq_le_radiusSq w]
    apply cutoff_eq_snd
    calc
      (N:ℝ)^2 * F w + 1 ≤ (N:ℝ)^2 * M + (N:ℝ)^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) h₂
      _ = (N:ℝ)^2 * (M+1) := by ring
      _ ≤ (N:ℝ)^2 * (N:ℝ)^2 := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
      _ = (N:ℝ)^4 := by ring
      _ ≤ (N:ℝ)^4 * (radiusSq w-R^2) :=
        le_mul_of_one_le_right (by positivity) hr
  simp [cutoff,hc]

theorem cutoff_eventually_outside (n : ℕ) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℝ, 1 ≤ R → ∀ F : Coord n → ℝ,
      (∀ z ∈ closedBall 0 (R+2), |F z| ≤ M) → ∀ w : Coord n, R + 1 ≤ ‖w‖ →
        cutoff R N F w = (N:ℝ)^4 * (radiusSq w-R^2) :=
  (cutoff_threshold M).mono fun _ h _ hR _ hF _ hw => cutoff_outside hR h.1 h.2 hF hw

private theorem cutoff_le_add (N : ℕ) (hε : 0 ≤ ε)
    (h : ∀ z ∈ closedBall 0 (R+2), F z ≤ G z + ε) (w : Coord n) :
    cutoff R N F w ≤ cutoff R N G w + (N:ℝ)^2 * ε := by
  have he : 0 ≤ (N:ℝ)^2 * ε := mul_nonneg (sq_nonneg _) hε
  unfold cutoff
  split_ifs with hw
  · have h₁ := mul_le_mul_of_nonneg_left
      (h w (by simpa only [mem_closedBall,dist_zero_right] using hw)) (sq_nonneg (N:ℝ))
    rw [mul_add] at h₁
    have h₂ : (N:ℝ)^4 * (radiusSq w-R^2) ≤ (N:ℝ)^4 * (radiusSq w-R^2) + (N:ℝ)^2 * ε :=
      le_add_of_nonneg_right he
    have ht := smoothMax_mono zero_lt_one h₁ h₂
    rw [smoothMax_translate] at ht
    exact ht
  exact le_add_of_nonneg_right he

/-- The cutoff map is uniformly Lipschitz from the local sup norm on
the closed ball to the global sup norm, with scale factor N squared. -/
theorem cutoff_lipschitz (N : ℕ) (hε : 0 ≤ ε)
    (h : ∀ z ∈ closedBall 0 (R+2), |F z - G z| ≤ ε) (w : Coord n) :
    |cutoff R N F w - cutoff R N G w| ≤ (N:ℝ)^2 * ε := by
  have h₁ := cutoff_le_add (F := F) (G := G) (R := R) N hε
    (fun z hz => by linarith [(abs_le.mp (h z hz)).2]) w
  have h₂ := cutoff_le_add (F := G) (G := F) (R := R) N hε
    (fun z hz => by linarith [(abs_le.mp (h z hz)).1]) w
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
