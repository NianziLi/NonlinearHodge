import NonlinearBKNMorphism.Geometry.Coupling.ProperCoupling

/-!
# Corrected pullbacks for arbitrary comoments

The correction descends without a parallelism hypothesis. For a fixed
comoment defined on the curvature, corrected pullbacks agree for all
choices of inducing extension.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Graphs.Hamiltonian VectorField MeasureTheory
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]

variable (P : ComplexFiberBundleOver B V X S Y)
    (g : FiberwiseKahlerMetric P) (H : RealConnection B V P.f)

local instance inducedCorrectionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance inducedCorrectionRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local notation "E" => B × V

variable {M : FiberComoment B V P.f} {C : X → Coupling.TwoForm B}
    {Ω Ω₀ Ω₁ : Subfibrations.TwoForm (B × V) X}

/-- The two-form on the base that corrects the horizontal curvature
block for an inducing extension. -/
def Corrects (Ω : Subfibrations.TwoForm (B × V) X) (C : X → Coupling.TwoForm B)
    (ζ : Subfibrations.TwoForm B S) : Prop :=
  ∀ x a b, val Ω x ![H.lift x a,H.lift x b] + C x ![a,b] = val ζ (P.f x) ![a,b]

theorem correction_existsUnique [ConnectedSpace Y]
    (ind : Induces g H (fun x => bilinear (val Ω x)))
    (hs : Subfibrations.SmoothTwo Ω) (hc : Subfibrations.ClosedTwo Ω)
    (law : RelativeLaw g M) (rep : M.Represents H C) :
    ∃! ζ, Subfibrations.SmoothTwo ζ ∧ Corrects P H Ω C ζ := by
  have h := (relativeLaw_iff ind).mp law
  exact bundle_minimal (P := P) (K := H) hs hc
    (fun x a v hv => ind.orthogonal x a ⟨v,hv⟩)
    (M.smooth_along rep h) (M.curvature_hamiltonian rep h)

theorem corrected_pullback_eq
    (ind₀ : Induces g H (fun x => bilinear (val Ω₀ x)))
    (ind₁ : Induces g H (fun x => bilinear (val Ω₁ x)))
    {ζ₀ ζ₁ : Subfibrations.TwoForm B S}
    (h₀ : Corrects P H Ω₀ C ζ₀) (h₁ : Corrects P H Ω₁ C ζ₁)
    {u : S → X} (hu : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ u)
    (hr : Function.RightInverse u P.f) :
    Subfibrations.pullTwo B u Ω₁ - ζ₁ = Subfibrations.pullTwo B u Ω₀ - ζ₀ :=
  corrected_independent P.smooth
    (fun x => LinearMap.toContinuousLinearMap (H.lift x)) H.right
    (fun x a v hv => ⟨ind₀.orthogonal x a ⟨v,hv⟩,ind₁.orthogonal x a ⟨v,hv⟩⟩)
    (fun x a b ha hb => (ind₀.restricts x ⟨a,ha⟩ ⟨b,hb⟩).trans
      (ind₁.restricts x ⟨a,ha⟩ ⟨b,hb⟩).symm) C ζ₀ ζ₁ h₀ h₁ hu hr

/-- The final assertion of Lemma 4.8. Connected fibers are used for
existence of the corrections. The base need not be connected. -/
theorem induced_forms_independent [ConnectedSpace Y]
    (ind₀ : Induces g H (fun x => bilinear (val Ω₀ x)))
    (ind₁ : Induces g H (fun x => bilinear (val Ω₁ x)))
    (hs₀ : Subfibrations.SmoothTwo Ω₀) (hc₀ : Subfibrations.ClosedTwo Ω₀)
    (hs₁ : Subfibrations.SmoothTwo Ω₁) (hc₁ : Subfibrations.ClosedTwo Ω₁)
    (law : RelativeLaw g M) (h : CurvatureInDomain H M) :
    (∃! ζ₀, Subfibrations.SmoothTwo ζ₀ ∧ Corrects P H Ω₀ h.form ζ₀) ∧
    (∃! ζ₁, Subfibrations.SmoothTwo ζ₁ ∧ Corrects P H Ω₁ h.form ζ₁) ∧
    ∀ ζ₀ ζ₁, Corrects P H Ω₀ h.form ζ₀ → Corrects P H Ω₁ h.form ζ₁ →
      ∀ u : S → X, ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ u → Function.RightInverse u P.f →
        Subfibrations.pullTwo B u Ω₁ - ζ₁ = Subfibrations.pullTwo B u Ω₀ - ζ₀ :=
  ⟨correction_existsUnique P g H ind₀ hs₀ hc₀ law h.represents,
    correction_existsUnique P g H ind₁ hs₁ hc₁ law h.represents,
    fun _ _ h₀ h₁ _ hu hr => corrected_pullback_eq P g H ind₀ ind₁ h₀ h₁ hu hr⟩

end NonlinearBKNMorphism.Coupling.Global
