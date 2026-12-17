import ComplexFiberBundle.Geometry.Mabuchi.BesselData

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ComplexFiberBundle.Analysis.Elliptic.Bessel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E ι I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth tests with support compactly contained in the local domain. -/
def TestOn (U : Set E) (χ : E → ℝ) : Prop := Test χ ∧ tsupport χ ⊆ U

theorem TestOn.mul_right {U : Set E} {χ a : E → ℝ} (h : TestOn U χ)
    (ha : ContDiff ℝ ∞ a) : TestOn U (χ * a) := by
  refine ⟨⟨h.1.1.mul ha,h.1.2.mul_right⟩,?_⟩
  apply Subset.trans _ h.2
  apply closure_mono
  intro x hx
  exact fun he => hx (by simp [he])

variable [MeasurableSpace E] [Fintype ι] [Fintype I]

/-- Localized weak equation with fourth-order principal perturbations
and a finite sum of lower-order terms supported in the domain. -/
def LocalEquation (b : Module.Basis ι ℝ E) (μ : Measure E)
    (U : Set E) (u : E → ℝ) (d : I → E → ℝ) (w : I → List ι) : Prop :=
  ∀ χ, TestOn U χ → ∃ (m : ℕ) (a : Fin m → E → ℝ) (v : Fin m → List ι),
    (∀ j, TestOn U (a j)) ∧ (∀ j, (v j).length ≤ 3) ∧
    ∀ f, Test f → (∫ x, (u * χ) x * op b f x ∂μ) =
      (∑ i, ∫ x, ((u * χ) * d i) x * jet b (w i) f x ∂μ) +
        ∑ j, ∫ x, (u * a j) x * jet b (v j) f x ∂μ

end ComplexFiberBundle.Analysis.Elliptic.Bessel
