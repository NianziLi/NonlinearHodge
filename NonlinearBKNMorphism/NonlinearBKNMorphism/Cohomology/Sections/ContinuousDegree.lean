import NonlinearBKNMorphism.Cohomology.Sections.SmoothCylinder
import NonlinearBKNMorphism.Cohomology.Sections.HomotopyDegree

/-!
# Continuous homotopies and the section degree

A continuous homotopy of the underlying maps suffices. Its time slices
need not be sections. After smoothing the homotopy, integration in time
gives a global one-form on the source.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner

open Coupling Coupling.Global Graphs.Hamiltonian
open scoped Manifold ContDiff

section Pullback

variable {B E S X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ,B) ∞ S] [CompactSpace S] [T2Space S]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

/-- Smooth maps in a single continuous homotopy class pull a closed
two-form back to representatives differing by an exact form. -/
theorem Homotopy.exact_pullback_sub_homotopic
    {α : Subfibrations.TwoForm E X} {f g : S → X}
    (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ f) (hg : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ g)
    (hs : Subfibrations.SmoothTwo α) (hc : Subfibrations.ClosedTwo α)
    (h : ContinuousMap.Homotopic ⟨f,hf.continuous⟩ ⟨g,hg.continuous⟩) :
    ExactTwo (Subfibrations.pullTwo B g α - Subfibrations.pullTwo B f α) := by
  obtain ⟨G,hG,h₀,h₁⟩ := smooth_homotopy (F := E) 𝓘(ℝ,B) hf hg h
  exact Homotopy.exact_pullback_sub hG hs hc h₁ h₀

end Pullback

universe u v w z

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Sections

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
  (u : SmoothSection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (hn : 0 < Module.finrank ℂ B)
  (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1))

local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "W" => (fun x => bilinear (Global.val ωX x))

include hn hd in
/-- Lemma 3.5 for a continuous homotopy between the two smooth sections. -/
theorem section_degree_continuous_homotopy (v : SmoothSection B V P.f)
    (hs : Subfibrations.SmoothTwo ωX) (hc : Subfibrations.ClosedTwo ωX)
    (h : ContinuousMap.Homotopic ⟨u.map,u.smooth.continuous⟩ ⟨v.map,v.smooth.continuous⟩) :
    wedgeDegree Ω hΩ (sectionForm u W) = wedgeDegree Ω hΩ (sectionForm v W) := by
  obtain ⟨G,hG,h₀,h₁⟩ := smooth_homotopy (F := B × V) 𝓘(ℝ,B) u.smooth v.smooth h
  exact section_degree_homotopy (P := P) u ωX Ω hΩ hn hd v hs hc G hG h₀ h₁

end NonlinearBKNMorphism.Bochner
