import NonlinearBKNMorphism.Geometry.Correspondence.VerticalNijenhuis
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalAdapted
import NonlinearBKNMorphism.Geometry.Correspondence.FiberNewlander
import NonlinearBKNMorphism.Geometry.Correspondence.RelativeAtlasCoordinates

/-!
# Adapted coordinates from the relative complex structure

A smooth trivialization supplies the real product chart. The vertical
Newlander–Nirenberg theorem applies to its coordinate endomorphism by
the three intrinsic properties of the given vertical complex structure.
Saturation over a base neighborhood only uses preconnectedness of the
typical fiber.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian

open Sections TopologicalSpace
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)

/-- Every point has an adapted chart for the given fiber complex
structure, even when the total space carries no complex atlas. -/
theorem adapted_at (y : X) :
    ∃ c : Adapted (B := B) (V := V) P.f P.J, y ∈ c.total.source := by
  let _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨p,hp⟩ := ProductPatch.existsAt P y
  obtain ⟨e,he,hu,hd⟩ := FiberNewlander.verticalComplexCoordinates
    p.c.open_target (p.c.map_source hp) p.modelJ_smooth
    (fun _ hz => p.modelJ_square hz) (fun _ hz => p.modelJ_nijenhuis hz)
  obtain ⟨c,hc,_⟩ := p.adapted_of_model hp e he hu hd
  exact ⟨c,hc⟩

/-- An intrinsic relatively complex bundle admits simultaneous
coordinates for all fibers over a base neighborhood. -/
theorem adapted_of_bundle [PreconnectedSpace Y] (H : RealConnection B V P.f) :
    ∃ (U : X → Opens (B × V)) (ι : X → Type v),
      Nonempty ((x : X) → AdaptedCoordinates (P := P) H x (U x) (ι x)) :=
  adapted_of_relative_atlas (P := P) (adapted_at P) H

end NonlinearBKNMorphism.Graphs.Hamiltonian
