import NonlinearBKNMorphism.Geometry.Coupling.LocalComoment
import NonlinearBKNMorphism.Geometry.Coupling.VerticalExtension

/-!
# Hamiltonian law of the normalized fiberwise comoment

The total potential is smooth for every smooth family of Hamiltonian
fields. The proof applies to a smooth bundle without identifying the
complex structures in any chosen bundle coordinates.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor Sections Subfibrations MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

open NzLean.ComplexGeometry.Definition21
universe u v w z r

variable {B V : Type u} {X : Type v} {S : Type w} {Z : Type z} {Y : Type r}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [T2Space S] [SecondCountableTopology S]
    [TopologicalSpace Z] [ChartedSpace V Z] [T2Space Z] [IsManifold 𝓘(ℝ,V) ∞ Z]
    [SecondCountableTopology Z]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y] [CompactSpace Y]
    (P : ComplexFiberBundleOver B V X S Z) {W : Subfibrations.TwoForm (B × V) X}
    (F : ∀ s, SymplecticSlice V Y P.f s W)

local instance momentBundleBase : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance momentBundleRank : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    (H : RealConnection B V P.f)
    (hw : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B P.f W)

local notation "E" => B × V
local notation "μ" => SymplecticSlice.comoment F

include H hw hc in
theorem bundle_moment_law : (μ).HamiltonianLaw W := by
  intro r ξ hξ x hx
  have hn (s : S) (hs : s ∈ (chartAt B r).source) :=
    SymplecticSlice.admissible_normalized F hξ hs
  obtain ⟨U,e,hu,tr⟩ := P.locallyTrivial (P.f x)
  have h := RelativeCover.smooth_relative_primitive tr F P.smooth hw hc
    (bundle_symplectic_covers P F) (ξ := ξ) (g := (μ).value ξ) (R := (chartAt B r).source)
    (fun y hy => (hξ y hy).1) hu hx (chartAt B r).open_source hn
  exact ⟨h,(F (P.f x)).differential_total H (hn _ hx) x rfl (h.mdifferentiableAt (by simp))⟩

end NonlinearBKNMorphism.Coupling.Global


