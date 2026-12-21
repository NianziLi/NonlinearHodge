import NonlinearBKNMorphism.Analysis.Bochner.Energy
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Stokes for chart-localized top forms

In an oriented real chart the derivative of a compactly supported
codimension-one form is a sum of directional derivatives. We prove the
integral vanishes by integration by parts. The interface below requires
a finite chart decomposition of the primitive and the ordinary change
of variables for the reference density.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Measure
variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (ν : Measure E) [IsAddHaarMeasure ν]

/-- A change of variables for a density with respect to the base volume.
The scalar `jac` includes extension by zero outside the coordinate patch. -/
structure DensityChart where
  chart : OpenPartialHomeomorph S E
  jac : S → ℝ
  outside : ∀ s ∉ chart.source, jac s = 0
  positive : ∀ s ∈ chart.source, 0 < jac s
  transfer : ∀ f : E → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ chart.target →
    Integrable (fun s => jac s * f (chart s)) μ ∧
    (∫ s, jac s * f (chart s) ∂μ) = ∫ x, f x ∂ν

/-- A finite sum of derivatives of compactly supported chart coefficients.
Signs from omitting a basis vector may be absorbed into each coefficient. -/
def LocalizedDifferential (ρ : S → ℝ) : Prop :=
  ∃ (k : ℕ) (c : Fin k → DensityChart μ ν) (a : Fin k → E → ℝ) (v : Fin k → E),
    (∀ i, ContDiff ℝ 1 (a i)) ∧ (∀ i, HasCompactSupport (a i)) ∧
    (∀ i, tsupport (a i) ⊆ (c i).chart.target) ∧
    ∀ s, ρ s = ∑ i, (c i).jac s * fderiv ℝ (a i) ((c i).chart s) (v i)

theorem chart_stokes (a : E → ℝ) (v : E) (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) :
    (∫ x, fderiv ℝ a x v ∂ν) = 0 := by
  have hd := (ha.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have hi : Integrable (fun x => fderiv ℝ a x v) ν :=
    hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := ν)
    (f := fun _ : E => (1 : ℝ)) (g := a) (v := v)
    (by simp) (by simpa using hi)
    (by simpa using (ha.continuous.integrable_of_hasCompactSupport (μ := ν) hc))
    (fun _ _ => differentiableAt_const _) (fun _ _ => ha.differentiable one_ne_zero _)
  simpa using h

theorem localized_stokes {ρ : S → ℝ} (hρ : LocalizedDifferential μ ν ρ) :
    Integrable ρ μ ∧ (∫ s, ρ s ∂μ) = 0 := by
  obtain ⟨k, c, a, v, hs, hc, ht, h⟩ := hρ
  have g (i : Fin k) := (c i).transfer (fun x => fderiv ℝ (a i) x (v i))
    (((hs i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    ((hc i).fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans (ht i))
  rw [funext h]
  refine ⟨integrable_finsetSum _ fun i _ => (g i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (g i).1]
  exact Finset.sum_eq_zero fun i _ => (g i).2.trans (chart_stokes ν _ _ (hs i) (hc i))

/-- Invariance of the degree after a localized exact change of the top
form. Both terms use the same reference volume and base metric. -/
theorem degree_congr_of_localized {B : Type*} [AddCommGroup B] [Module ℂ B] {n : ℕ}
    (e : S → Module.Basis (Fin n) ℂ B) (α β : S → B → B → ℝ)
    (hα : Integrable (fun s => contraction (e s) (α s) / n) μ)
    (hβ : Integrable (fun s => contraction (e s) (β s) / n) μ)
    (h : LocalizedDifferential μ ν (fun s =>
      contraction (e s) (α s) / n - contraction (e s) (β s) / n)) :
    degree μ e α = degree μ e β := by
  apply sub_eq_zero.mp
  unfold degree
  rw [← integral_sub hα hβ]
  exact (localized_stokes μ ν h).2

end NonlinearBKNMorphism.Bochner
