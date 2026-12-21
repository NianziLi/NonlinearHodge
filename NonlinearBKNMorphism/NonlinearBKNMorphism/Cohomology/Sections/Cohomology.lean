import NonlinearBKNMorphism.Analysis.Integration.Stokes
import NonlinearBKNMorphism.Algebra.ExteriorPowers.Wedge

/-!
# Dependence on cohomology classes

This is the differential algebra step of Lemma 3.5, with a localized
chart presentation of exact top-degree forms. The geometric inputs still
required are the differential algebra of the base, the representation of
the forms, and (for a homotopy) its cochain homotopy operator.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open MeasureTheory Measure

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Only parity, the square-zero law and graded Leibniz are used from
the de Rham algebra. The involution acts by (-1)^k on k-forms. -/
structure Differential (A : Type*) [Ring A] [Algebra ℝ A] where
  d : A →ₗ[ℝ] A
  sign : A →ₐ[ℝ] A
  involutive : Function.Involutive sign
  odd : ∀ a, sign (d a) = -d (sign a)
  square : ∀ a, d (d a) = 0
  leibniz : ∀ a b, d (a * b) = d a * b + sign a * d b

namespace Differential
variable (D : Differential A)

/-- Equality of two even cohomology classes presented by closed forms. -/
def SameClass (a b : A) : Prop :=
  D.sign a = a ∧ D.d a = 0 ∧ D.sign b = b ∧ D.d b = 0 ∧ ∃ u, a - b = D.d u

theorem sameClass_refl {a : A} (he : D.sign a = a) (hc : D.d a = 0) :
    D.SameClass a a := ⟨he, hc, he, hc, 0, by simp⟩

/-- Explicit primitive for the difference of the two wedges. -/
theorem wedge_difference {a a' b b' : A} (ha : D.SameClass a a')
    (hb : D.SameClass b b') : ∃ u, a * b - a' * b' = D.d u := by
  obtain ⟨_, _, he', hc', p, hp⟩ := ha
  obtain ⟨_, hc, _, _, q, hq⟩ := hb
  refine ⟨p * b + a' * q, ?_⟩
  rw [map_add, D.leibniz, D.leibniz, he', hc, hc', mul_zero, zero_mul,
    add_zero, zero_add, ← hp, ← hq, sub_mul, mul_sub]
  abel

/-- The chain homotopy formula produces an exact difference on a closed
input. This argument uses neither a normalized volume form nor a metric. -/
theorem pullback_sameClass {R : Type*} [Ring R] [Algebra ℝ R] (X : Differential R)
    (u v : R →ₐ[ℝ] A) (K : R →ₗ[ℝ] A)
    (even_u : ∀ x, D.sign (u x) = u (X.sign x))
    (even_v : ∀ x, D.sign (v x) = v (X.sign x))
    (du : ∀ x, D.d (u x) = u (X.d x))
    (dv : ∀ x, D.d (v x) = v (X.d x))
    (homotopy : ∀ x, u x - v x = D.d (K x) + K (X.d x))
    (x : R) (he : X.sign x = x) (hc : X.d x = 0) : D.SameClass (u x) (v x) :=
  ⟨by rw [even_u, he], by rw [du, hc, map_zero], by rw [even_v, he],
    by rw [dv, hc, map_zero], K x, by rw [homotopy, hc, map_zero, add_zero]⟩

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (ν : Measure E) [IsAddHaarMeasure ν]
    (top : A →ₗ[ℝ] (S → ℝ))

/-- Lemma 3.5, for a differential algebra with chart-localized derivatives.
`top` is the scalar coefficient of the top form in the reference density.
The two changes of representatives are independent. -/
theorem topological_invariance (charts : ∀ w, LocalizedDifferential μ ν (top (D.d w)))
    {a a' b b' : A} (ha : D.SameClass a a') (hb : D.SameClass b b')
    (h : Integrable (top (a * b)) μ) (h' : Integrable (top (a' * b')) μ) :
    (∫ s, top (a * b) s ∂μ) = ∫ s, top (a' * b') s ∂μ := by
  obtain ⟨w, hw⟩ := D.wedge_difference ha hb
  have H := (localized_stokes μ ν (charts w)).2
  rw [← hw, map_sub] at H
  exact sub_eq_zero.mp ((integral_sub h h').symm.trans H)

/-- Apply the preceding descent to the normalized degree of Section 3.1.
Here `b` represents the *closed power* ω_S^(n-1), not necessarily a power
of a closed two-form. -/
theorem degree_invariance {B : Type*} [AddCommGroup B] [Module ℂ B] {n : ℕ}
    (charts : ∀ w, LocalizedDifferential μ ν (top (D.d w)))
    (e : S → Module.Basis (Fin n) ℂ B) (α β : S → B → B → ℝ)
    {a a' b b' : A} (ha : D.SameClass a a') (hb : D.SameClass b b')
    (h : Integrable (top (a * b)) μ) (h' : Integrable (top (a' * b')) μ)
    (left : top (a * b) = fun s => contraction (e s) (α s) / n)
    (right : top (a' * b') = fun s => contraction (e s) (β s) / n) :
    degree μ e α = degree μ e β := by
  unfold degree
  rw [← left, ← right]
  exact D.topological_invariance μ ν top charts ha hb h h'

section Presentation

variable {B : Type*} [AddCommGroup B] [Module ℂ B] [Module ℝ B]
    [IsScalarTower ℝ ℂ B] {n : ℕ} (e : S → Module.Basis (Fin n) ℂ B)

/-- Evaluate a differential form in each tangent exterior algebra.
The top coefficient is specified on the volume line. -/
structure Presentation (top : A →ₗ[ℝ] (S → ℝ)) (e : S → Module.Basis (Fin n) ℂ B) where
  atPoint : S → A →ₐ[ℝ] ExteriorAlgebra ℝ (B →ₗ[ℝ] ℝ)
  readVolume : ∀ s x r, atPoint s x = (r : ℝ) • baseOmega (e s) ^ n → top x s = r

variable {e top}
omit [TopologicalSpace S] [MeasurableSpace S] in
theorem Presentation.top_wedge (G : Presentation top e)
    (hn : 0 < n) {a b : A} {α : S → B → B → ℝ}
    (ha : ∀ s, G.atPoint s a = exterior (e s) (α s))
    (hb : ∀ s, G.atPoint s b = baseOmega (e s) ^ (n - 1)) :
    top (a * b) = fun s => contraction (e s) (α s) / n := by
  funext s
  apply G.readVolume
  rw [map_mul, ha, hb, wedge_contraction _ hn]

/-- Equality for fixed semi-Kähler base by changing the closed two-form.
Here the coefficient of the wedge is deduced inside the exterior algebra. -/
theorem degree_of_sameClass (G : Presentation top e)
    (charts : ∀ w, LocalizedDifferential μ ν (top (D.d w))) (hn : 0 < n)
    {a a' b : A} (ha : D.SameClass a a') (he : D.sign b = b) (hc : D.d b = 0)
    {α β : S → B → B → ℝ}
    (left : ∀ s, G.atPoint s a = exterior (e s) (α s))
    (right : ∀ s, G.atPoint s a' = exterior (e s) (β s))
    (base : ∀ s, G.atPoint s b = baseOmega (e s) ^ (n - 1))
    (h : Integrable (top (a * b)) μ) (h' : Integrable (top (a' * b)) μ) :
    degree μ e α = degree μ e β :=
  D.degree_invariance μ ν top charts e α β ha (D.sameClass_refl he hc) h h'
    (G.top_wedge hn left base) (G.top_wedge hn right base)

end Presentation
end Differential
end NonlinearBKNMorphism.Bochner
