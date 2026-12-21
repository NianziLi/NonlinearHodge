import NonlinearBKNMorphism.Cohomology.Sections.Cohomology
import NonlinearBKNMorphism.Analysis.Bochner.Sections

/-!
# The vertical tangent class and the degree of a section

The Chern–Weil representative in Example 3.7 is an input. The formula
uses the splitting of the projection pullback by the section pullback,
and the localized Stokes theorem for the difference of representatives.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory Measure
open scoped Manifold ContDiff
open NonlinearBKNMorphism.Sections
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace Differential

variable {A R : Type*} [Ring A] [Algebra ℝ A] [Ring R] [Algebra ℝ R]
    (D : Differential A) (X : Differential R)

/-- Pulling back cohomologous representatives along an even cochain map. -/
theorem sameClass_map (p : R →ₐ[ℝ] A)
    (parity : ∀ x, D.sign (p x) = p (X.sign x))
    (comm : ∀ x, D.d (p x) = p (X.d x))
    {a b : R} (h : X.SameClass a b) : D.SameClass (p a) (p b) := by
  obtain ⟨ha, hda, hb, hdb, w, hw⟩ := h
  exact ⟨by rw [parity, ha], by rw [comm, hda, map_zero], by rw [parity, hb],
    by rw [comm, hdb, map_zero], p w, by rw [← map_sub, hw, comm]⟩

variable {B E S : Type*} [AddCommGroup B] [Module ℂ B] [Module ℝ B]
    [IsScalarTower ℝ ℂ B] {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (ν : Measure E) [IsAddHaarMeasure ν]
    {top : A →ₗ[ℝ] (S → ℝ)} {e : S → Module.Basis (Fin n) ℂ B}
    (G : Presentation top e)

/-- Example 3.7. Here `c₁` is a Chern–Weil representative of the vertical
tangent class, `fStar` is pullback by the projection, and `uStar` by a section.
The reference degree is against the semi-Kähler power `b`. -/
theorem degree_vertical_tangent
    (charts : ∀ w, LocalizedDifferential μ ν (top (D.d w))) (hn : 0 < n)
    (fStar : A →ₐ[ℝ] R) (uStar : R →ₐ[ℝ] A)
    (section_eq : ∀ x, uStar (fStar x) = x)
    (parity : ∀ x, D.sign (uStar x) = uStar (X.sign x))
    (comm : ∀ x, D.d (uStar x) = uStar (X.d x))
    (b η : A) (he : D.sign b = b) (hc : D.d b = 0)
    (base : ∀ s, G.atPoint s b = baseOmega (e s) ^ (n - 1))
    (c : ℝ) (total c₁ : R) (hclass : X.SameClass total (c • c₁ + fStar η))
    (α ρ ζ : S → B → B → ℝ)
    (hw : ∀ s, G.atPoint s (uStar total) = exterior (e s) (α s))
    (hr : ∀ s, G.atPoint s (uStar c₁) = exterior (e s) (ρ s))
    (hz : ∀ s, G.atPoint s η = exterior (e s) (ζ s))
    (iw : Integrable (top (uStar total * b)) μ)
    (ir : Integrable (top (uStar c₁ * b)) μ) (iz : Integrable (top (η * b)) μ) :
    degree μ e α = c * degree μ e ρ + degree μ e ζ := by
  have h := D.sameClass_map X uStar parity comm hclass
  rw [map_add, map_smul, section_eq] at h
  have hsum : top ((c • uStar c₁ + η) * b) = c • top (uStar c₁ * b) + top (η * b) := by
    rw [add_mul, smul_mul_assoc, map_add, map_smul]
  have isum : Integrable (top ((c • uStar c₁ + η) * b)) μ := by
    rw [hsum]
    exact (ir.const_mul c).add iz
  have eq := D.topological_invariance μ ν top charts h (D.sameClass_refl he hc) iw isum
  rw [hsum] at eq
  unfold degree
  rw [← G.top_wedge hn hw base, ← G.top_wedge hn hr base, ← G.top_wedge hn hz base, eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add (ir.const_mul c) iz, integral_const_mul]

end Differential

section Scaling
variable {S B : Type*} [MeasurableSpace S] [AddCommGroup B] [Module ℂ B]
    {n : ℕ} (μ : Measure S) (e : S → Module.Basis (Fin n) ℂ B)

/-- Scaling also holds directly for the form definition of degree. -/
theorem degree_smul (c : ℝ) (α : S → B → B → ℝ) :
    degree μ e (c • α) = c * degree μ e α := by
  unfold degree
  rw [← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, contraction, ← Finset.mul_sum, mul_div_assoc]

end Scaling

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
  (u : SmoothSection B V P.f)
  (W : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)


/-- The Kähler–Einstein normalization in Example 3.7. Take `W = ρ_{X/S}`
and `λ > 0` as in the example. -/
theorem degree_ke_vertical_tangent [MeasurableSpace S] (μ : Measure S)
    (e : S → Module.Basis (Fin n) ℂ B) (l : ℝ) :
    degree μ e (sectionForm u (fun x => l⁻¹ • W x)) =
      l⁻¹ * degree μ e (sectionForm u W) :=
  degree_smul μ e l⁻¹ (sectionForm u W)

end NonlinearBKNMorphism.Bochner
