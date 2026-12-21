import NonlinearBKNMorphism.Geometry.Correspondence.BundleMetrics
import NonlinearBKNMorphism.Geometry.Correspondence.TotalSection

/-!
# The same Hamiltonian bundle data for sections and morphisms

The vertical Euclidean model and its isometry are constructed from the
fiberwise Kähler metric. The direction along a section is obtained by
evaluating the fields of the original bundle at the section.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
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

open Coupling

variable (A : AlmostConnection P) (D : QuotientDbar P)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    (hs : SmoothConjugateField P θbar)

open Graphs Graphs.SmoothMorphism

/-- Pointwise coordinates, chosen independently of any section. -/
def verticalModel (x : X) : Graphs.Hermitian.Model (fiberHermitian P g x) (firstDim P x) := by
  let _ : FiniteDimensional ℝ B := Module.Finite.trans ℂ B
  let _ : FiniteDimensional ℝ (RealT B V x) := inferInstanceAs (FiniteDimensional ℝ (B × V))
  exact Classical.choice ((fiberHermitian P g x).model_nonempty (P.square x))

variable {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)] [∀ x, Module ℝ (L x)]
    (ζ : S → B →ₗ[ℝ] B →ₗ[ℝ] ℝ)
    (p : FactorData (inducedJ P H) (realHiggs P θ) (shiftedHorizontal P H θ θbar hs)
      (fiberHermitian P g) (verticalModel g) W ζ L)
    (fr : S → Module.Basis (Fin n) ℂ B)

local notation "e₀" => (fun s => fiberEquiv (verticalModel g (u.map s)))
local notation "C₀" => sectionComponents P u A D θ θbar fr e₀
local notation "d₀" => (fun (s : S) (i : Fin n) => p.dir (u.map s) (fr s i))
local notation "ζ₀" => (fun (s : S) (v w : B) => ζ s v w)

theorem section_compatible : Frame.Compatible C₀ d₀ where
  theta s i := p.theta (u.map s) (fr s i)
  thetaBar s i := by
    have a := p.bar (u.map s) (fr s i)
    rw [shifted_anti] at a
    exact a
  preserves s i := p.preserves (u.map s) (fr s i)
  pseudo s i := p.pseudo (u.map s) (fr s i)

include p in
theorem section_induces : Induces g H W where
  alternating := p.alt
  restricts x a b := (p.res x a b).trans (fiberHermitian_im P g x a b)
  orthogonal x r v := by
    have h := p.orth x r v
    rw [shifted_unshift] at h
    exact h

variable [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasureOnCompacts μ]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    (ν : Measure B) [Measure.IsAddHaarMeasure ν]

/-- Corollary 4.19 with the original bundle data of the graph criterion. -/
theorem bundle_section_correspondence
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) (hn : 0 < n)
    (hρ : Continuous (fun s => contraction (fr s) (sectionForm u W s - ζ₀ s)))
    {atlas : VolumeAtlas μ ν} {balanced : Balanced atlas n}
    (α : Primitive balanced) (hα : RealizesAlpha C₀ d₀ α) :
    IsFlat u (totalConnection P H θ θbar hs) ↔
      IsHiggsSection P u D θ ∧ degree μ fr (sectionForm u W - ζ₀) = 0 := by
  refine section_hodge_total g u H W A D θ θbar fr e₀ d₀ μ ν ζ₀ hs hA hD
    (section_induces g H W θ θbar hs ζ p) hn
    (fun s => fiberCoordinates_norm (verticalModel g (u.map s)))
    (section_compatible g u H W A D θ θbar hs ζ p fr)
    (fun s i => p.curvature (u.map s) (fr s i)) ?_ hρ α hα
  intro s i
  have q := p.coupling (u.map s) (fr s i)
  rw [shifted_unshift, shifted_unshift, u.right] at q
  exact q

end NonlinearBKNMorphism.Bochner
