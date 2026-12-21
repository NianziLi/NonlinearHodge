import NonlinearBKNMorphism.Geometry.KahlerFibrations.FiberwiseKahlerMetric
import NonlinearBKNMorphism.Geometry.Sections.FirstOrder
import NonlinearBKNMorphism.Analysis.Bochner.Energy

/-!
# Nonlinear BKN for smooth sections

We use the complex bundle and fiberwise Kähler metric of the first paper
and the covariant derivatives of Section 2. Only the restriction and the
orthogonal splitting of the ambient form are needed. In particular there
is no assumption that the total form or the base form is closed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory NonlinearBKNMorphism.Sections
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z} {n : ℕ}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (g : FiberwiseKahlerMetric P) (u : SmoothSection B V P.f)
  (H : RealConnection B V P.f)
  (W : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)

/-- A real alternating tensor restricting to the prescribed vertical form
and inducing the prescribed lift. No regularity is needed in this argument. -/
structure Induces : Prop where
  alternating : ∀ x, (W x).IsAlt
  restricts : ∀ (x : X) (a b : verticalSpace B V P.f x),
    W x a.val b.val = g.omegaRel.form x a b
  orthogonal : ∀ (x : X) (a : B) (b : verticalSpace B V P.f x), W x (H.lift x a) b.val = 0

/-- The vertical extension ω_∇ of the fiber form. -/
def connectionForm (x : X) : RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ :=
  (g.omegaRel.form x).compl₁₂ (verticalProjection H x) (verticalProjection H x)

theorem connectionForm_induces : Induces g H (connectionForm g H) where
  alternating x a := g.omegaRel.alternating x (verticalProjection H x a)
  restricts x a b := by
    simp only [connectionForm, LinearMap.compl₁₂_apply, verticalProjection_vertical]
  orthogonal x a b := by
    simp only [connectionForm, LinearMap.compl₁₂_apply, verticalProjection_horizontal,
      map_zero, LinearMap.zero_apply]

/-- Pullback via the actual manifold derivative of u. -/
def sectionForm (s : S) : B → B → ℝ := pull (W (u.map s)) (du u s)

/-- The horizontal term is evaluated on horizontal lifts at the section. -/
def horizontalForm (s : S) : B → B → ℝ := pull (W (u.map s)) (H.lift (u.map s))

theorem connectionForm_horizontal : horizontalForm u H (connectionForm g H) = 0 := by
  funext s a b
  simp only [horizontalForm, pull, connectionForm, LinearMap.compl₁₂_apply,
    verticalProjection_horizontal, map_zero, Pi.zero_apply]

/-- Squared norm of ∂u in a unitary base frame. -/
def partialSq (e : Module.Basis (Fin n) ℂ B) (s : S) : ℝ :=
  normSq e (g.omegaRel.form (u.map s)) (P.J (u.map s)) (partialReal P u H s)

/-- Squared norm of ∂̄u in the same frame. -/
def dbarSq (e : Module.Basis (Fin n) ℂ B) (s : S) : ℝ :=
  normSq e (g.omegaRel.form (u.map s)) (P.J (u.map s)) (dbarReal P u H s)

/-- Proposition 3.1 (prop:pointwise_identity). -/
theorem section_pointwise_identity (hW : Induces g H W)
    (s : S) (e : Module.Basis (Fin n) ℂ B) :
    partialSq g u H e s - dbarSq g u H e s =
      contraction e (sectionForm u W s - horizontalForm u H W s) := by
  refine pointwise_identity (P.J (u.map s)) (g.omegaRel.form (u.map s))
    (P.square (u.map s)) (g.omegaRel.invariant (u.map s)) (g.omegaRel.alternating (u.map s))
    e (W (u.map s)) (hW.alternating (u.map s)) Subtype.val (du u s)
    (H.lift (u.map s)) (realDerivative u H s) ?_ (hW.restricts _) (hW.orthogonal _)
  intro b
  rw [realDerivative_apply, add_sub_cancel]

/-- Corollary 3.3 (cor:energy_id) for a section. We take μ = ω_S^n,
and state the analytic hypotheses as integrability of the four terms. -/
theorem section_energy_identity [MeasurableSpace S] (μ : Measure S)
    (hW : Induces g H W) (hn : 0 < n) (e : S → Module.Basis (Fin n) ℂ B)
    (hp : Integrable (fun s => partialSq g u H (e s) s) μ)
    (hq : Integrable (fun s => dbarSq g u H (e s) s) μ)
    (hα : Integrable (fun s => contraction (e s) (sectionForm u W s)) μ)
    (hβ : Integrable (fun s => contraction (e s) (horizontalForm u H W s)) μ) :
    (∫ s, partialSq g u H (e s) s ∂μ) - (∫ s, dbarSq g u H (e s) s ∂μ) =
      (n : ℝ) * (degree μ e (sectionForm u W) - degree μ e (horizontalForm u H W)) :=
  integrate_contraction μ hn e _ _ _ _ hp hq hα hβ fun s =>
    section_pointwise_identity g u H W hW s (e s)

end NonlinearBKNMorphism.Bochner
