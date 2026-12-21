import NonlinearBKNMorphism.Analysis.Bochner.UnitaryVolume
import NonlinearBKNMorphism.Geometry.Correspondence.SemiKahlerSection

/-!
# Exterior degrees of sections

The measure is the one defined by the top exterior power of the
Hermitian form. The degree is the integral of the exterior product
with its penultimate power. Bases for evaluating the pointwise norms
are selected from the same Hermitian form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open MeasureTheory TopologicalSpace Coupling
open scoped Manifold Topology ContDiff

universe u v w z


open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Definition216
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Vanishing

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
  {P : ComplexFiberBundleOver B V X S Y}
  (g : FiberwiseKahlerMetric P) (u : SmoothSection B V P.f)
  (H : RealConnection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (hn : 0 < Module.finrank ℂ B)

open Graphs.Hamiltonian

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "vol" => wedgeVolume Ω hΩ
local notation "W" => (fun x => bilinear (Global.val ωX x))
local notation "fr" => unitaryFrame Ω hΩ
local notation "n" => Module.finrank ℂ B

include hn in
/-- Corollary 3.3 with the actual exterior products and no frame data. -/
theorem wedgeBKNEnergy (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D)
    (hW : Induces g H W) (hc : Subfibrations.SmoothTwo ωX) :
    (∫ s, partialOpSq g u A (fr s) s ∂vol) - (∫ s, dbarOpSq g u D (fr s) s ∂vol) =
      (n : ℝ) * (wedgeDegree Ω hΩ (sectionForm u W) -
        wedgeDegree Ω hΩ (horizontalForm u H W)) := by
  simp only [wedgeDegree_eq_degree hΩ hn, wedgeVolume_eq_metric hΩ]
  exact hermitianBKNEnergy g u H ωX fr Ω hΩ (unitaryFrame_spec Ω hΩ) hn A D hA hD hW hc

include hn in
/-- Theorem 3.12 with exterior degree and total volume ∫ Ω^n. -/
theorem wedge_degree_obstruction (D : QuotientDbar P) (hD : InducesDbar P H D)
    (hW : Induces g H W) (hc : Subfibrations.SmoothTwo ωX)
    (hu : ∀ s, dbar P u D s = 0) :
    (∫ s, partialSq g u H (fr s) s ∂vol) +
        (∫ s, horizontalTrace (P := P) H W fr (u.map s) ∂vol) =
      (n : ℝ) * wedgeDegree Ω hΩ (sectionForm u W) ∧
    ((∀ s, 0 ≤ horizontalTrace (P := P) H W fr (u.map s)) →
      0 ≤ wedgeDegree Ω hΩ (sectionForm u W) ∧
      (wedgeDegree Ω hΩ (sectionForm u W) = 0 ↔
        IsFlat u H ∧ Set.range u.map ⊆ (horizontalTrace (P := P) H W fr) ⁻¹' {0})) ∧
    ∀ κ : ℝ, (∀ s, κ ≤ horizontalTrace (P := P) H W fr (u.map s)) →
      κ / n * (vol).real Set.univ ≤ wedgeDegree Ω hΩ (sectionForm u W) := by
  simp only [wedgeDegree_eq_degree hΩ hn, wedgeVolume_eq_metric hΩ]
  exact hermitian_degree_obstruction g u H ωX fr Ω hΩ (unitaryFrame_spec Ω hΩ) hn D hD hW hc hu

open Global
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [ConnectedSpace Y]
    {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}
    {L : X → Type*} [∀ x, LieRing (L x)] [∀ x, LieAlgebra ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    {E ι : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]

include hn in
/-- Corollary 4.19 on a semi-Kähler base. The correction is independent of
the section and the criterion only involves the corrected exterior degree. -/
theorem wedge_section_correspondence
    (hd : SemiKahler Ω hΩ)
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    (par : ∀ x, LocalParallel c x)
    (ind : Induces g H W) (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (smooth : Subfibrations.SmoothTwo ωX) (closed : Subfibrations.ClosedTwo ωX)
    (hm : SmoothAlong (V := V) P.f (realPotential c))
    (ham : CurvatureHamiltonian H ωX (realPotential c))
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    ∃! η : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo η ∧ Corrected c ωX η ∧
      ∀ u : SmoothSection B V P.f, IsFlat u (totalConnection P H θ θbar hs) ↔
        IsHiggsSection P u D θ ∧ wedgeDegree Ω hΩ
          (sectionForm u W - (fun s a b => Global.val η s ![a,b])) = 0 := by
  simp only [wedgeDegree_eq_degree hΩ hn]
  exact intrinsic_balanced_section g H ωX fr Ω hΩ (unitaryFrame_spec Ω hΩ) hn hd
    c hs par ind hf hg smooth closed hm ham A D hA hD

end NonlinearBKNMorphism.Bochner
