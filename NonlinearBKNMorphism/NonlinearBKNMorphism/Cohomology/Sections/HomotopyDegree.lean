import NonlinearBKNMorphism.Cohomology.Sections.HomotopyPullback
import NonlinearBKNMorphism.Cohomology.Sections.ExactDegree

/-!
# Smooth homotopy invariance of the section degree

Intermediate maps need not be sections. The primitive on the base is
constructed from the smooth homotopy and closedness of the ambient form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open Coupling Coupling.Global Graphs.Hamiltonian
open scoped Manifold ContDiff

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
  (u : SmoothSection B V P.f)
  (ωX : Subfibrations.TwoForm (B × V) X)
  [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace S] [BorelSpace S] [CompactSpace S]
  (Ω : Subfibrations.TwoForm B S)
  (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
  (hn : 0 < Module.finrank ℂ B)

open Graphs.Hamiltonian

local instance homotopySectionBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance homotopySectionReal : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

local notation "W" => (fun x => bilinear (Global.val ωX x))


variable (hd : ClosedPowerOn Ω (Module.finrank ℂ B - 1))


include hn hd in
/-- Lemma 3.5 for the endpoints of a smooth homotopy. -/
theorem section_degree_homotopy (v : SmoothSection B V P.f)
    (hs : Subfibrations.SmoothTwo ωX) (hc : Subfibrations.ClosedTwo ωX)
    (F : ℝ × S → X) (hF : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,B)) 𝓘(ℝ,B × V) ∞ F)
    (h₀ : ∀ s, F (0,s) = u.map s) (h₁ : ∀ s, F (1,s) = v.map s) :
    wedgeDegree Ω hΩ (sectionForm u W) = wedgeDegree Ω hΩ (sectionForm v W) :=
  (section_degree_eq_of_exact_sub (P := P) v ωX Ω hΩ hn hd u ωX hs hs
    (Homotopy.exact_pullback_sub hF hs hc h₁ h₀)).symm

include hn hd in
/-- Changing the ambient representative by an exact form also preserves
the degree of each smooth section. -/
theorem section_degree_change_representative (τ : Subfibrations.TwoForm (B × V) X)
    (hs : Subfibrations.SmoothTwo ωX) (ht : Subfibrations.SmoothTwo τ)
    (he : ExactTwo (ωX - τ)) :
    wedgeDegree Ω hΩ (sectionForm u W) =
      wedgeDegree Ω hΩ (sectionForm u (fun x => bilinear (val τ x))) := by
  apply section_degree_eq_of_exact_sub (P := P) u ωX Ω hΩ hn hd u τ hs ht
  have eq : Subfibrations.pullTwo B u.map (ωX - τ) =
      Subfibrations.pullTwo B u.map ωX - Subfibrations.pullTwo B u.map τ := by
    funext s
    apply ContinuousAlternatingMap.ext
    intro w
    rfl
  rw [← eq]
  exact he.pull u.smooth

end NonlinearBKNMorphism.Bochner

