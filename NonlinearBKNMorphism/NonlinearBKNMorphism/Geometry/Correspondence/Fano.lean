import NonlinearBKNMorphism.Geometry.Correspondence.SmoothSection
import NonlinearBKNMorphism.Cohomology.Sections.Degree

/-!
# The vertical degree criterion in Theorem 1.5

The form ρ represents the first Chern class of the relative tangent
bundle. The normalization is Ric / (2π) = l ω on each fiber. We work
with the chosen representative and zero basic correction.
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
  (ρ : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x →ₗ[ℝ] ℝ)

open Coupling

variable (A : AlmostConnection P) (D : QuotientDbar P)
    (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
    {E L : S → Type*} [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)]
    [∀ s, LieRing (L s)] [∀ s, LieAlgebra ℂ (L s)] [∀ s, Module ℝ (L s)]
    (fr : S → Module.Basis (Fin n) ℂ B) (e : (s : S) → P.T10 (u.map s) ≃ₗ[ℂ] E s)
    (d : (s : S) → Fin n → Direction (E s) (L s))

local notation "C₀" => sectionComponents P u A D θ θbar fr e

variable [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    (ν : Measure B) [Measure.IsAddHaarMeasure ν]

/-- Flatness for the total connection is equivalent to the Higgs
condition and vanishing of the vertical Chern–Weil degree. -/
theorem fano_section_criterion (l : ℝ) (hl : 0 < l) (K : RealConnection B V P.f)
    (hK : IsTotalConnection P A D θ θbar K)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) (hW : Induces g H (fun x => l⁻¹ • ρ x))
    (hn : 0 < n) (unitary : ∀ s v, ‖e s v‖ ^ 2 = verticalNormSq g (u.map s) v)
    (h : Frame.Compatible C₀ d) (flat : ∀ s i, (d s i).curvature = 0)
    (coupling : ∀ s i, horizontalForm u H (fun x => l⁻¹ • ρ x) s (fr s i) (Complex.I • fr s i) =
      -(d s i).μ (diag ⁅(d s i).A, (d s i).B⁆))
    (hp : Continuous (Frame.prime C₀)) (hq : Continuous (Frame.doublePrime C₀))
    (hc : Continuous (Frame.conjugate C₀)) (he : Continuous (Frame.energy C₀))
    (hd : Continuous (Frame.divergence C₀ d))
    {atlas : VolumeAtlas μ ν} {balanced : Balanced atlas n}
    (α : Primitive balanced) (hα : RealizesAlpha C₀ d α) :
    IsFlat u K ↔ IsHiggsSection P u D θ ∧ degree μ fr (sectionForm u ρ) = 0 := by
  have hh := section_hodge_correspondence g u H (fun x => l⁻¹ • ρ x)
    A D θ θbar fr e d 0 μ ν K hK hA hD hW hn unitary h flat
    (by simpa using coupling) hp hq hc he hd α hα
  rw [sub_zero, degree_ke_vertical_tangent, mul_eq_zero] at hh
  simpa only [inv_ne_zero hl.ne', false_or] using hh

end NonlinearBKNMorphism.Bochner
