import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Rotation invariant averaging kernels

Only scalar rotations by a unit complex number are needed. The support
condition leaves room to differentiate translated integrals locally.
-/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology Pointwise

namespace NonlinearBKNMorphism.ProjectiveMonodromy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [MeasurableSpace E]

/-- A smooth probability density invariant under scalar rotations. -/
structure AveragingKernel (μ : Measure E) (r : ℝ) where
  φ : E → ℝ
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ w, 0 ≤ φ w
  support : tsupport φ ⊆ ball 0 (r / 2)
  rotation : ∀ (u : ℂ), ‖u‖ = 1 → ∀ w, φ (u • w) = φ w
  mass : (∫ w, φ w ∂μ) = 1

namespace AveragingKernel

variable {μ : Measure E} {r : ℝ} (k : AveragingKernel μ r)

/-- The translate average of a complex-valued function. -/
def avg (g : E → ℂ) (x : E) : ℂ := ∫ w, k.φ w • g (x + w) ∂μ

theorem eq_zero {w : E} (hw : w ∉ closedBall 0 (r / 2)) : k.φ w = 0 := by
  by_contra hn
  exact hw (ball_subset_closedBall (k.support (subset_tsupport _ hn)))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integral_eq_ball (g : E → F) (x : E) :
    (∫ w, k.φ w • g (x + w) ∂μ) =
      ∫ w in closedBall 0 (r / 2), k.φ w • g (x + w) ∂μ := by
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw =>
    by rw [k.eq_zero hw, zero_smul]

variable [BorelSpace E] [μ.IsAddHaarMeasure]

theorem integral_eq_translate {K : Set E} (g : E → F) (hr : 0 < r) {x : E} (hx : x ∈ K) :
    (∫ w, k.φ w • g (x + w) ∂μ) =
      ∫ z in K + closedBall 0 r, k.φ (z - x) • g z ∂μ := by
  symm
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa only [add_sub_cancel_left] using
      (integral_add_left_eq_self (fun z => k.φ (z - x) • g z) x (μ := μ)).symm
  · intro z hz
    have hn : z - x ∉ closedBall 0 (r / 2) := fun h =>
      hz ⟨x,hx,z-x,closedBall_subset_closedBall (half_le_self hr.le) h,add_sub_cancel _ _⟩
    rw [k.eq_zero hn,zero_smul]

end AveragingKernel

end NonlinearBKNMorphism.ProjectiveMonodromy
