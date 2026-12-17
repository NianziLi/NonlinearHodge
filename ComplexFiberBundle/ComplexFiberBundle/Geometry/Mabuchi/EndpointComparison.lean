import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Set
namespace ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)

/-- Scalar quantities at the ends of a single perturbed segment.
The two one-sided K-energy derivatives are compared in the same
direction.  The common real number is the slope of the affine
Monge-Ampère energy.  No differentiability of the midpoint is needed. -/
structure Bounds (a b m : Y → ℝ) (ε : ℝ) where
  left : Y → ℝ
  right : Y → ℝ
  middle : Y → ℝ
  v : Y → ℝ
  w : Y → ℝ
  first : ℝ
  last : ℝ
  slope : ℝ
  s : ℝ
  pos : 0 < s
  nearLeft : ∀ x, |left x - a x| ≤ ε
  nearRight : ∀ x, |right x - b x| ≤ ε
  nearMid : ∀ x, |middle x - m x| ≤ ε
  initial : ∀ x, v x ≤ 2 * (middle x - left x)
  final : ∀ x, 2 * (right x - middle x) ≤ w x
  vi : Integrable v μ
  wi : Integrable w μ
  ordered : first ≤ last
  leftError : |first + s * ((∫ x, v x ∂μ) - slope)| ≤ s * ε
  rightError : |last + s * ((∫ x, w x ∂μ) - slope)| ≤ s * ε

variable {μ} {a b m : Y → ℝ} {ε : ℝ}

theorem Bounds.integral_gap (h : Bounds μ a b m ε) :
    (∫ x, h.w x ∂μ) - (∫ x, h.v x ∂μ) ≤ 2 * ε := by
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [(abs_le.mp h.leftError).1,(abs_le.mp h.rightError).2,h.ordered]

theorem Bounds.point_gap (h : Bounds μ a b m ε) (x : Y) :
    2 * (a x + b x - 2 * m x) ≤ h.w x - h.v x + 8 * ε := by
  linarith only [h.initial x,h.final x,(abs_le.mp (h.nearLeft x)).1,
    (abs_le.mp (h.nearRight x)).1,(abs_le.mp (h.nearMid x)).2]

theorem Bounds.chord_estimate [IsFiniteMeasure μ] (h : Bounds μ a b m ε)
    (hi : Integrable (fun x => a x + b x - 2 * m x) μ) :
    (∫ x, a x + b x - 2 * m x ∂μ) ≤ (1 + 4 * μ.real univ) * ε := by
  have hle := integral_mono (hi.const_mul 2) ((h.wi.sub h.vi).add (integrable_const (8 * ε)))
    (show (fun x => 2 * (a x + b x - 2 * m x)) ≤
      (fun x => h.w x - h.v x + 8 * ε) from h.point_gap)
  simp only [Pi.add_apply,Pi.sub_apply] at hle
  have hsub : Integrable (fun x => h.w x - h.v x) μ := h.wi.sub h.vi
  rw [integral_const_mul,integral_add hsub (integrable_const (8 * ε)),
    integral_sub h.wi h.vi,integral_const,smul_eq_mul] at hle
  linarith only [hle,h.integral_gap]

/-- Vanishing of the midpoint defect from arbitrarily accurate first-order
endpoint perturbations, with no uniform control of their C² sizes. -/
theorem midpoint_identity [TopologicalSpace Y] [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ]
    (hd : Continuous (fun x => a x + b x - 2 * m x))
    (hi : Integrable (fun x => a x + b x - 2 * m x) μ)
    (hc : ∀ x, 2 * m x ≤ a x + b x)
    (perturb : ∀ ε : ℝ, 0 < ε → Nonempty (Bounds μ a b m ε)) (x : Y) :
    2 * m x = a x + b x := by
  by_contra hne
  have hp : 0 < ∫ x, a x + b x - 2 * m x ∂μ :=
    integral_pos_of_integrable_nonneg_ne_zero hd hi
      (fun y => sub_nonneg.mpr (hc y)) (x := x) (sub_ne_zero.mpr (Ne.symm hne))
  let d := ∫ x, a x + b x - 2 * m x ∂μ
  let c := 1 + 4 * μ.real univ
  have hμ : 0 ≤ μ.real univ := measureReal_nonneg
  have hcp : 0 < c := by dsimp [c]; linarith
  have hp' : 0 < d := hp
  obtain ⟨h⟩ := perturb (d / 2 / c) (div_pos (half_pos hp') hcp)
  have he : d ≤ c * (d / 2 / c) := h.chord_estimate hi
  rw [mul_div_cancel₀ _ hcp.ne'] at he
  exact (not_lt_of_ge he) (half_lt_self hp')

end ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
end
