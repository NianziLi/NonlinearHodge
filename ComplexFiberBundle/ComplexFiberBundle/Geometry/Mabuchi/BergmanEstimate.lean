import ComplexFiberBundle.Geometry.Mabuchi.BergmanTests
import ComplexFiberBundle.Geometry.Mabuchi.BergmanBochner
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000

variable {n : ℕ}

open scoped ENNReal InnerProductSpace
variable {φ T : Coord n → ℝ} {D f g : Coord n → ℂ}

/-- The Levi form in the parameter and spatial variables, evaluated at
the parameter derivative D and the pure parameter Levi entry T. -/
def BlockLevi (φ : Coord n → ℝ) (D : Coord n → ℂ) (T : Coord n → ℝ) : Prop :=
  ∀ z (a : ℂ) (y : Coord n),
    0 ≤ T z * ‖a‖ ^ 2 + 2 * (∑ l, bar l D z * a * conj (y l)).re +
      (∑ j, ∑ l, hessian φ j l z * y j * conj (y l)).re

theorem integrable_test_product (hφ : ContDiff ℝ ∞ φ) (hf : Differentiable ℂ f)
    (hD : ContDiff ℝ ∞ D) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun z => D z * f z * conj (g z) * (weight φ z : ℂ)) :=
  (((hD.continuous.mul hf.continuous).mul (smooth_conj hg).continuous).mul
    (smooth_real (smooth_weight hφ)).continuous).integrable_of_hasCompactSupport
    (((compact_conj hc).mul_left (f := fun z => D z * f z)).mul_right
      (f' := fun z => (weight φ z : ℂ)))

theorem hol_adjoint_factor (j : Fin n) (hφ : ContDiff ℝ ∞ φ) (hf : Differentiable ℂ f)
    (hD : ContDiff ℝ ∞ D) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    pairing φ (fun z => D z * f z) (adj φ j g) =
      pairing φ (fun z => bar j D z * f z) g := by
  have hi := integrable_test_product hφ hf (smooth_bar j hD) hg hc
  have hi' := integrable_test_product hφ hf hD (smooth_adj j hφ hg) (compact_adj φ j hc)
  let G := fun z => conj (g z) * (weight φ z : ℂ)
  have hG : ContDiff ℝ ∞ G := (smooth_conj hg).mul (smooth_real (smooth_weight hφ))
  have hcG : HasCompactSupport G := (compact_conj hc).mul_right
  have h := integral_hol_bar_zero j hf (hD.mul hG) (hcG.mul_left (f := D))
  have he (z) : f z * bar j (fun w => D w * G w) z =
      bar j D z * f z * conj (g z) * (weight φ z : ℂ) -
      D z * f z * conj (adj φ j g z) * (weight φ z : ℂ) := by
    rw [bar_mul j (hD.differentiable (by simp) z) (hG.differentiable (by simp) z)]
    unfold G
    rw [bar_weighted_conj j hφ hg]
    ring
  simp_rw [he] at h
  rw [integral_sub hi hi'] at h
  exact (sub_eq_zero.mp h).symm

theorem hol_laplacian_factor (hφ : ContDiff ℝ ∞ φ) (hf : Differentiable ℂ f)
    (hD : ContDiff ℝ ∞ D) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    pairing φ (fun z => D z * f z) (laplacian φ g) =
      ∫ z, ∑ j, bar j D z * f z * conj (bar j g z) * (weight φ z : ℂ) := by
  have hi (j) := integrable_test_product hφ hf hD
    (smooth_adj j hφ (smooth_bar j hg)) (compact_adj φ j (compact_bar j hc))
  have hi' (j) := integrable_test_product hφ hf (smooth_bar j hD) (smooth_bar j hg)
    (compact_bar j hc)
  unfold pairing laplacian
  simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (fun j _ => hi j),
    integral_finsetSum Finset.univ (fun j _ => hi' j)]
  exact Finset.sum_congr rfl fun j _ =>
    hol_adjoint_factor j hφ hf hD (smooth_bar j hg) (compact_bar j hc)

theorem test_pointwise (h : BlockLevi φ D T) (f g : Coord n → ℂ) (z : Coord n) :
    2 * (∑ l, bar l D z * f z * conj (bar l g z) * (weight φ z : ℂ)).re ≤
      T z * ‖f z‖ ^ 2 * weight φ z +
      (∑ j, ∑ l, hessian φ j l z * bar j g z * conj (bar l g z)).re * weight φ z := by
  have hv := h z (-(f z)) (fun j => bar j g z)
  simp only [norm_neg, mul_neg, neg_mul, Finset.sum_neg_distrib, Complex.neg_re] at hv
  simp only [← Finset.sum_mul, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, sub_zero]
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (weight_pos φ z).le

theorem test_hessian_integrable (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    Integrable (fun z => (∑ j, ∑ l, hessian φ j l z * bar j g z *
      conj (bar l g z)).re * weight φ z) := by
  let H := fun j l z => hessian φ j l z * bar j g z * conj (bar l g z) * (weight φ z : ℂ)
  have hi (j l) : Integrable (H j l) :=
    integrable_pairing hφ ((smooth_hessian j l hφ).mul (smooth_bar j hg))
      (smooth_bar l hg) (.inr (compact_bar l hc))
  have hs : Integrable (fun z => (∑ j, ∑ l, H j l z).re) :=
    (integrable_finsetSum Finset.univ (fun j _ =>
      integrable_finsetSum Finset.univ (fun l _ => hi j l))).re
  simpa only [H, ← Finset.sum_mul, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, sub_zero] using hs

theorem test_pairing_bound (hφ : ContDiff ℝ ∞ φ) (hD : ContDiff ℝ ∞ D)
    (h : BlockLevi φ D T) (hf : Differentiable ℂ f)
    (hb : Integrable (fun z => T z * ‖f z‖ ^ 2 * weight φ z))
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    2 * (pairing φ (fun z => D z * f z) (laplacian φ g)).re ≤
      (∫ z, T z * ‖f z‖ ^ 2 * weight φ z) + (∫ z, ‖laplacian φ g z‖ ^ 2 * weight φ z) := by
  let A := fun z => ∑ l, bar l D z * f z * conj (bar l g z) * (weight φ z : ℂ)
  have hi : Integrable A := integrable_finsetSum _ fun j _ =>
    integrable_test_product hφ hf (smooth_bar j hD) (smooth_bar j hg) (compact_bar j hc)
  have hr : (∫ z, A z).re = ∫ z, (A z).re := (integral_re hi).symm
  have hh := test_hessian_integrable hφ hg hc
  refine le_trans ?_ (add_le_add le_rfl (bochner_inequality φ g hφ hg hc))
  rw [hol_laplacian_factor hφ hf hD hg hc]
  change 2 * (∫ z, A z).re ≤ _
  rw [hr, ← integral_const_mul, ← integral_add hb hh]
  exact integral_mono (hi.re.const_mul _) (hb.add hh) (test_pointwise h f g)

theorem test_distance_bound (hφ : ContDiff ℝ ∞ φ) (hD : ContDiff ℝ ∞ D)
    (h : BlockLevi φ D T) (hf : Differentiable ℂ f)
    (hb : Integrable (fun z => T z * ‖f z‖ ^ 2 * weight φ z))
    (u : Lp ℂ 2 (wVol φ)) (hu : u =ᵐ[wVol φ] (fun z => D z * f z)) :
    ∀ v ∈ Submodule.span ℂ (tests φ), 2 * (⟪v,u⟫_ℂ).re ≤
      (∫ z, T z * ‖f z‖ ^ 2 * weight φ z) + ‖v‖ ^ 2 := by
  intro v hv
  obtain ⟨g,hg,hc,hv'⟩ := span_tests_subset φ hv
  have he : ‖v‖ ^ 2 = ∫ z, ‖laplacian φ g z‖ ^ 2 * weight φ z := by
    rw [← mass_norm, mass_ae hv', mass_density hφ.continuous]
  rw [inner_pairing_test hφ hv' hu, he]
  exact test_pairing_bound hφ hD h hf hb hg hc

theorem block_levi_distance (hφ : ContDiff ℝ ∞ φ) (hD : ContDiff ℝ ∞ D)
    (h : BlockLevi φ D T) (hf : Differentiable ℂ f)
    (hb : Integrable (fun z => T z * ‖f z‖ ^ 2 * weight φ z))
    (u : Lp ℂ 2 (wVol φ)) (hu : u =ᵐ[wVol φ] (fun z => D z * f z)) :
    ∃ v ∈ bergman φ, ‖u - v‖ ^ 2 ≤ ∫ z, T z * ‖f z‖ ^ 2 * weight φ z :=
  test_distance u _ (test_distance_bound hφ hD h hf hb u hu)


end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
