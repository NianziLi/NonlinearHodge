import ComplexFiberBundle.Geometry.HarmonicMetrics.SimpsonIndependence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The integral step in independence of the harmonic reduction

The geometric input is the integrated Bochner identity for the flat
identity section in the harmonic Hom bundle, including the vanishing
integral of its Laplacian. The measure and the two squared norms refer
to the same choice of Kähler and harmonic metrics.
-/

noncomputable section

open MeasureTheory

namespace NonlinearHodge.PaperGeometry.SimpsonReduction

variable {X B D V ι : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]

/-- Integration of the nonnegative squared norms forces both Hom equations
everywhere, and faithfulness recovers the two principal operators. -/
theorem eq_of_harmonicHom_identity_integral
    (dρ : D →ₗ[ℂ] Module.End ℂ V) (injective : Function.Injective dρ)
    (U : ι → Set X) (covers : ∀ x, ∃ i, x ∈ U i)
    (A₁ A₂ φ₁ φ₂ : X → B → D)
    (dbarSq higgsSq : X → ℝ)
    (hdbar : Continuous dbarSq) (hhiggs : Continuous higgsSq)
    (pdbar : ∀ x, 0 ≤ dbarSq x) (phiggs : ∀ x, 0 ≤ higgsSq x)
    (dbarZero : ∀ i x, x ∈ U i → dbarSq x = 0 → ∀ b,
      homOperator dρ (A₁ x b) (A₂ x b) LinearMap.id = 0)
    (higgsZero : ∀ i x, x ∈ U i → higgsSq x = 0 → ∀ b,
      homOperator dρ (φ₁ x b) (φ₂ x b) LinearMap.id = 0)
    (bochner : ∫ x, (dbarSq x + higgsSq x) ∂μ = 0) :
    A₁ = A₂ ∧ φ₁ = φ₂ := by
  let F : X → ℝ := fun x => dbarSq x + higgsSq x
  have cont : Continuous F := hdbar.add hhiggs
  have integ : Integrable F μ := cont.integrable_of_hasCompactSupport
    (isClosed_tsupport F).isCompact
  have nonneg : (0 : X → ℝ) ≤ F := fun x => add_nonneg (pdbar x) (phiggs x)
  have ae0 : F =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg nonneg integ).mp bochner
  have eq0 : F = 0 := Measure.eq_of_ae_eq ae0 cont continuous_const
  apply eq_of_harmonicHom_identity dρ injective U covers A₁ A₂ φ₁ φ₂
  intro i x hx b
  have h : dbarSq x + higgsSq x = 0 := congrFun eq0 x
  have a : dbarSq x = 0 := by linarith [pdbar x,phiggs x]
  have p : higgsSq x = 0 := by linarith [pdbar x,phiggs x]
  exact ⟨dbarZero i x hx a b,higgsZero i x hx p b⟩

end NonlinearHodge.PaperGeometry.SimpsonReduction
