import NonlinearBKNMorphism.Analysis.Bochner.Pointwise
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrating the nonlinear BKN identity

The base volume measure is taken without division by n!. Integrability
is kept explicit to allow noncompact bases. The equality of our density
with the coefficient of the wedge product is proved in `Bochner.Wedge`.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open MeasureTheory

variable {S B : Type*} [MeasurableSpace S] {n : ℕ} [AddCommGroup B] [Module ℂ B]

/-- Degree computed against the base volume measure `ω_S^n`. -/
def degree (μ : Measure S) (e : S → Module.Basis (Fin n) ℂ B)
    (α : S → B → B → ℝ) : ℝ :=
  ∫ s, contraction (e s) (α s) / n ∂μ

theorem scale_degree (μ : Measure S) (hn : 0 < n)
    (e : S → Module.Basis (Fin n) ℂ B) (α : S → B → B → ℝ) :
    (n : ℝ) * degree μ e α = ∫ s, contraction (e s) (α s) ∂μ := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold degree
  rw [← integral_const_mul]
  simp only [mul_div_cancel₀ _ h]

theorem contraction_sub (e : Module.Basis (Fin n) ℂ B) (α β : B → B → ℝ) :
    contraction e (α - β) = contraction e α - contraction e β := by
  simp only [contraction, Pi.sub_apply, Finset.sum_sub_distrib]

/-- Integration step for Corollary 3.3. -/
theorem integrate_contraction (μ : Measure S) (hn : 0 < n)
    (e : S → Module.Basis (Fin n) ℂ B) (α β : S → B → B → ℝ)
    (p q : S → ℝ) (hp : Integrable p μ) (hq : Integrable q μ)
    (hα : Integrable (fun s => contraction (e s) (α s)) μ)
    (hβ : Integrable (fun s => contraction (e s) (β s)) μ)
    (h : ∀ s, p s - q s = contraction (e s) (α s - β s)) :
    (∫ s, p s ∂μ) - (∫ s, q s ∂μ) = (n : ℝ) * (degree μ e α - degree μ e β) := by
  rw [mul_sub, scale_degree μ hn, scale_degree μ hn,
    ← integral_sub hp hq, ← integral_sub hα hβ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s =>
    (h s).trans (contraction_sub _ _ _))

/-- The integrated BKN identity for a measurable family of real tangent
spaces. The norm and contraction integrands are computed from the same
horizontal lift, differential and ambient two-form. -/
theorem energy_identity (μ : Measure S) (hn : 0 < n)
    (e : S → Module.Basis (Fin n) ℂ B)
    {V T : S → Type*}
    [∀ s, AddCommGroup (V s)] [∀ s, Module ℝ (V s)]
    [∀ s, AddCommGroup (T s)] [∀ s, Module ℝ (T s)]
    (J : (s : S) → V s →ₗ[ℝ] V s) (ω : (s : S) → V s →ₗ[ℝ] V s →ₗ[ℝ] ℝ)
    (hJ : ∀ s a, J s (J s a) = -a)
    (inv : ∀ s a b, ω s (J s a) (J s b) = ω s a b) (alt : ∀ s, (ω s).IsAlt)
    (W : (s : S) → T s →ₗ[ℝ] T s →ₗ[ℝ] ℝ) (altW : ∀ s, (W s).IsAlt)
    (ι : (s : S) → V s → T s) (du H : (s : S) → B → T s) (D : (s : S) → B → V s)
    (decomp : ∀ s v, du s v = H s v + ι s (D s v))
    (restricts : ∀ s a b, W s (ι s a) (ι s b) = ω s a b)
    (orth : ∀ s a b, W s (H s a) (ι s b) = 0)
    (hp : Integrable (fun s => normSq (e s) (ω s) (J s) (part10 (J s) (D s))) μ)
    (hq : Integrable (fun s => normSq (e s) (ω s) (J s) (part01 (J s) (D s))) μ)
    (hα : Integrable (fun s => contraction (e s) (pull (W s) (du s))) μ)
    (hβ : Integrable (fun s => contraction (e s) (pull (W s) (H s))) μ) :
    (∫ s, normSq (e s) (ω s) (J s) (part10 (J s) (D s)) ∂μ) -
      (∫ s, normSq (e s) (ω s) (J s) (part01 (J s) (D s)) ∂μ) =
      (n : ℝ) * (degree μ e (fun s => pull (W s) (du s)) -
        degree μ e (fun s => pull (W s) (H s))) :=
  integrate_contraction μ hn e _ _ _ _ hp hq hα hβ fun s =>
    pointwise_identity (J s) (ω s) (hJ s) (inv s) (alt s) (e s) (W s) (altW s)
      (ι s) (du s) (H s) (D s) (decomp s) (restricts s) (orth s)

end NonlinearBKNMorphism.Bochner
