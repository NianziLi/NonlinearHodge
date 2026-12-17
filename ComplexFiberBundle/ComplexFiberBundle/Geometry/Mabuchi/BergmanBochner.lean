import ComplexFiberBundle.Geometry.Mabuchi.BergmanCommutation
import ComplexFiberBundle.Geometry.Mabuchi.BergmanAdjoint
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ}

variable {φ : Coord n → ℝ} {g : Coord n → ℂ}

/-- The two terms in the commutator computation, before taking real parts. -/
theorem bochner_term (j l : Fin n) (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    pairing φ (adj φ j (bar j g)) (adj φ l (bar l g)) =
      pairing φ (bar j (bar l g)) (bar j (bar l g)) +
      pairing φ (fun z => hessian φ j l z * bar j g z) (bar l g) := by
  have hl := smooth_bar l hg
  have hj := smooth_bar j hg
  have hcl := compact_bar l hc
  rw [pairing_adj l hφ (smooth_adj j hφ hj) hl (.inr hcl),
    bar_adj_comm l j hφ hj, bar_bar_comm l j hg,
    pairing_add_left hφ (smooth_adj j hφ (smooth_bar j hl))
      ((smooth_hessian j l hφ).mul hj) hl hcl,
    adj_pairing j hφ (smooth_bar j hl) hl (.inr hcl)]

theorem bochner_pairing (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    pairing φ (laplacian φ g) (laplacian φ g) =
      ∑ j, ∑ l, (pairing φ (bar j (bar l g)) (bar j (bar l g)) +
        pairing φ (fun z => hessian φ j l z * bar j g z) (bar l g)) := by
  let A := fun j => adj φ j (bar j g)
  have hA : ∀ j, ContDiff ℝ ∞ (A j) := fun j => smooth_adj j hφ (smooth_bar j hg)
  have hcA : ∀ j, HasCompactSupport (A j) := fun j => compact_adj φ j (compact_bar j hc)
  refine (pairing_sum_left A hφ hA (smooth_laplacian hφ hg)
    (fun j => .inl (hcA j))).trans ?_
  refine Finset.sum_congr rfl fun j _ =>
    (pairing_sum_right A hφ (hA j) hA (fun l => .inr (hcA l))).trans ?_
  exact Finset.sum_congr rfl fun l _ => bochner_term j l hφ hg hc

theorem pairing_square (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (pairing φ g g).re = ∫ z, ‖g z‖ ^ 2 * weight φ z := by
  have h := integral_re (integrable_pairing hφ hg hg (.inl hc))
  change (∫ z, (g z * conj (g z) * (weight φ z : ℂ)).re) = (pairing φ g g).re at h
  rw [← h]
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem hessian_pairing (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∑ j, ∑ l, pairing φ (fun z => hessian φ j l z * bar j g z) (bar l g)).re =
      ∫ z, (∑ j, ∑ l, hessian φ j l z * bar j g z * conj (bar l g z)).re * weight φ z := by
  let H := fun j l z => hessian φ j l z * bar j g z * conj (bar l g z) * (weight φ z : ℂ)
  have hi (j l) : Integrable (H j l) :=
    integrable_pairing hφ ((smooth_hessian j l hφ).mul (smooth_bar j hg))
      (smooth_bar l hg) (.inr (compact_bar l hc))
  have hj (j) : Integrable (fun z => ∑ l, H j l z) :=
    integrable_finsetSum Finset.univ (fun l _ => hi j l)
  have h := integral_re (integrable_finsetSum Finset.univ (fun j _ => hj j))
  change (∫ z, (∑ j, ∑ l, H j l z).re) = (∫ z, ∑ j, ∑ l, H j l z).re at h
  rw [integral_finsetSum Finset.univ (fun j _ => hj j)] at h
  have he (j : Fin n) : (∫ z, ∑ l, H j l z) = ∑ l, ∫ z, H j l z :=
    integral_finsetSum Finset.univ (fun l _ => hi j l)
  simp_rw [he] at h
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  simp only [H, ← Finset.sum_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

/-- Scalar weighted Bochner identity on the full complex coordinate space. -/
theorem bochner_identity (φ : Coord n → ℝ) (g : Coord n → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ z, ‖laplacian φ g z‖ ^ 2 * weight φ z) =
      (∑ j, ∑ l, ∫ z, ‖bar j (bar l g) z‖ ^ 2 * weight φ z) +
      ∫ z, (∑ j, ∑ l, hessian φ j l z * bar j g z * conj (bar l g z)).re * weight φ z := by
  rw [← pairing_square hφ (smooth_laplacian hφ hg) (compact_laplacian φ hc),
    bochner_pairing hφ hg hc, ← hessian_pairing hφ hg hc]
  simp_rw [Finset.sum_add_distrib]
  rw [Complex.add_re]
  congr 1
  simp only [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    pairing_square hφ (smooth_bar j (smooth_bar l hg)) (compact_bar j (compact_bar l hc))

theorem bochner_inequality (φ : Coord n → ℝ) (g : Coord n → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ z, (∑ j, ∑ l, hessian φ j l z * bar j g z * conj (bar l g z)).re * weight φ z) ≤
      ∫ z, ‖laplacian φ g z‖ ^ 2 * weight φ z := by
  rw [bochner_identity φ g hφ hg hc]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (weight_pos φ z).le)

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
