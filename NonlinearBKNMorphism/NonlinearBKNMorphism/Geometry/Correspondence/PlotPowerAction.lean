import NonlinearBKNMorphism.Geometry.Correspondence.WedgeAction
import NonlinearBKNMorphism.Analysis.Bochner.ExteriorPowerPlots

/-!
# The section criterion with intrinsic semi-Kähler input

The closedness hypothesis involves only the original base two-form,
tested on arbitrary smooth Euclidean plots. The parallel comoment
produces the same closed correction for every smooth section.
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
  (g : FiberwiseKahlerMetric P)
  (H : RealConnection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (hn : 0 < Module.finrank ℂ B)

open Graphs.Hamiltonian

local instance plotActionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance plotActionDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "W" => (fun x => bilinear (Global.val ωX x))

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
/-- Corollary 4.19 for a geometric realization of the Lie action.
The same closed correction works for every smooth section. -/
theorem plot_power_section_of_action
    (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1))
    (c : (x : X) → Presentation g H θ θbar x F (L x) (E x) (ι x))
    (hs : SmoothConjugateField P θbar)
    {m : FiberComoment B V P.f} (ρ : CurvatureAction c m)
    (law : m.HamiltonianLaw ωX) (par : m.Parallel H)
    (ind : Induces g H W) (hf : ∀ x, (c x).Flat) (hg : ∀ x, (c x).Higgs)
    (smooth : Subfibrations.SmoothTwo ωX) (closed : Subfibrations.ClosedTwo ωX)
    (A : AlmostConnection P) (D : QuotientDbar P)
    (hA : InducesPartial P H A) (hD : InducesDbar P H D) :
    ∃! η : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo η ∧
      Subfibrations.ClosedTwo η ∧ Corrected c ωX η ∧
      ∀ u : SmoothSection B V P.f, IsFlat u (totalConnection P H θ θbar hs) ↔
        IsHiggsSection P u D θ ∧ wedgeDegree Ω hΩ
          (sectionForm u W - (fun s a b => Global.val η s ![a,b])) = 0 := by
  have hc₀ := closedPower_of_plots hΩ (unitaryFrame_spec Ω hΩ) (realReference B) hn hd
  have rep := ρ.represents
  have hpar := ρ.toFiberAction.localParallel hs law par ind
  have hm := FiberComoment.smooth_along rep law
  have ham := FiberComoment.curvature_hamiltonian rep law
  obtain ⟨η,⟨hη,hc,hsec⟩,hu⟩ := closed_power_section_correspondence g H ωX Ω hΩ hn hc₀
    c hs hpar ind hf hg smooth closed hm ham A D hA hD
  refine ⟨η,⟨hη,?_,hc,hsec⟩,fun ζ hζ => hu ζ ⟨hζ.1,hζ.2.2⟩⟩
  have orth : ∀ x a v, Global.D (B × V) B P.f x v = 0 →
      Global.val ωX x ![H.lift x a,v] = 0 := fun x a v hv => ind.orthogonal x a ⟨v,hv⟩
  obtain ⟨ζ,⟨hζ,hcl,he⟩,_⟩ := bundle_minimal_closed rep law par smooth closed orth
  have eq : η = ζ := (bundle_minimal_of_comoment rep law smooth closed orth).unique
    ⟨hη,hc⟩ ⟨hζ,he⟩
  rw [eq]
  exact @hcl

end NonlinearBKNMorphism.Bochner

