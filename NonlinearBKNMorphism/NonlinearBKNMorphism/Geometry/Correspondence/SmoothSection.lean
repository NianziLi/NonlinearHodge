import NonlinearBKNMorphism.Geometry.Correspondence.Section
import NonlinearBKNMorphism.Geometry.Correspondence.Primitives
import NonlinearBKNMorphism.Geometry.Sections.SectionChart
import NonlinearBKNMorphism.Analysis.Bochner.Operators

/-!
# The correspondence for a smooth section of a complex fiber bundle

The two quotient splittings and the total real lift are the ones used in
Section 2. The degree below is computed by pulling the given two-form back
along the section using its manifold derivative.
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
    {E L : S → Type*} [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)]
    [∀ s, LieRing (L s)] [∀ s, LieAlgebra ℂ (L s)] [∀ s, Module ℝ (L s)]
    (fr : S → Module.Basis (Fin n) ℂ B) (e : (s : S) → P.T10 (u.map s) ≃ₗ[ℂ] E s)
    (d : (s : S) → Fin n → Direction (E s) (L s)) (ζ : S → B → B → ℝ)

local notation "C₀" => sectionComponents P u A D θ θbar fr e

/-- Theorem 4.13 on an actual section, in the harmonic case. The minimal
coupling equation is used only on horizontal lifts. -/
theorem section_kahler
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) (hW : Induces g H W)
    (unitary : ∀ s v, ‖e s v‖ ^ 2 = verticalNormSq g (u.map s) v)
    (h : Frame.Compatible C₀ d) (flat : ∀ s i, (d s i).curvature = 0)
    (coupling : ∀ s i, horizontalForm u H W s (fr s i) (Complex.I • fr s i) =
      -(d s i).μ (diag ⁅(d s i).A, (d s i).B⁆) + ζ s (fr s i) (Complex.I • fr s i))
    (s : S) :
    Frame.prime C₀ s - Frame.doublePrime C₀ s =
      contraction (fr s) (sectionForm u W s - ζ s) := by
  have aux (i : Fin n) : (C₀ s i).prime - (C₀ s i).doublePrime =
      (verticalNormSq g (u.map s) (partialOp P u A s (fr s i)) -
       verticalNormSq g (u.map s) (dbar P u D s (baseBar (fr s i)))) +
       (horizontalForm u H W s (fr s i) (Complex.I • fr s i) -
         ζ s (fr s i) (Complex.I • fr s i)) := by
    let a := (C₀ s i)
    let z := ζ s (fr s i) (Complex.I • fr s i)
    let r := horizontalForm u H W s (fr s i) (Complex.I • fr s i)
    have hi := harmonic_identity a.p a.q a.t a.b (‖a.p‖ ^ 2 - ‖a.q‖ ^ 2 + r)
      r z (d s i) (h.theta s i) (h.thetaBar s i) (by ring) (coupling s i)
      (h.preserves s i) (flat s i) (h.pseudo s i)
    change ‖a.p‖ ^ 2 + ‖a.b‖ ^ 2 - (‖a.q‖ ^ 2 + ‖a.t‖ ^ 2) = _
    rw [hi, add_sub_assoc]
    simp only [a, sectionComponents, unitary, r, z]
  have bkn := nonlinearBKN g u H W A D hA hD hW s (fr s)
  rw [contraction_sub] at bkn
  unfold Frame.prime Frame.doublePrime
  rw [← Finset.sum_sub_distrib]
  simp_rw [aux]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, contraction_sub]
  change partialOpSq g u A (fr s) s - dbarOpSq g u D (fr s) s +
    (contraction (fr s) (horizontalForm u H W s) - contraction (fr s) (ζ s)) = _
  rw [bkn]
  ring

variable [MeasurableSpace S] [OpensMeasurableSpace S] [CompactSpace S]
    (μ : Measure S) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    (ν : Measure B) [Measure.IsAddHaarMeasure ν]

/-- Corollary 4.19 for the two geometric section predicates. The horizontal
and vertical derivatives of the comoment are specified separately in
balanced charts. Their integral cancellation is derived. No assumption is made on either energy integral. -/
theorem section_hodge_correspondence (K : RealConnection B V P.f)
    (hK : IsTotalConnection P A D θ θbar K)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) (hW : Induces g H W)
    (hn : 0 < n) (unitary : ∀ s v, ‖e s v‖ ^ 2 = verticalNormSq g (u.map s) v)
    (h : Frame.Compatible C₀ d) (flat : ∀ s i, (d s i).curvature = 0)
    (coupling : ∀ s i, horizontalForm u H W s (fr s i) (Complex.I • fr s i) =
      -(d s i).μ (diag ⁅(d s i).A, (d s i).B⁆) + ζ s (fr s i) (Complex.I • fr s i))
    (hp : Continuous (Frame.prime C₀)) (hq : Continuous (Frame.doublePrime C₀))
    (hc : Continuous (Frame.conjugate C₀)) (he : Continuous (Frame.energy C₀))
    (hd : Continuous (Frame.divergence C₀ d))
    {atlas : VolumeAtlas μ ν} {balanced : Balanced atlas n}
    (α : Primitive balanced) (hα : RealizesAlpha C₀ d α) :
    IsFlat u K ↔ IsHiggsSection P u D θ ∧ degree μ fr (sectionForm u W - ζ) = 0 := by
  rw [flat_iff_frame P u A D θ θbar fr e hK, higgs_iff_frame P u A D θ θbar fr e]
  have eq : (∫ s, Frame.prime C₀ s ∂μ) - (∫ s, Frame.doublePrime C₀ s ∂μ) =
      (n : ℝ) * degree μ fr (sectionForm u W - ζ) :=
    Frame.integrate_degree μ C₀ hn _ hp hq
      (section_kahler g u H W A D θ θbar fr e d ζ hA hD hW unitary h flat coupling)
  obtain ⟨f, hg⟩ := Frame.degree_criterion hn hp eq
  exact ⟨fun a => ⟨Frame.flat_section_is_higgs C₀ d μ ν h hc he hd (alpha_localized C₀ d α hα) a, f a⟩,
    fun ⟨b, z⟩ => (hg b).2.mpr z⟩

end NonlinearBKNMorphism.Bochner
