import NonlinearBKNMorphism.Geometry.Correspondence.QuotientAtlas
import NonlinearBKNMorphism.Geometry.Subfibrations.ComplexQuotient

/-!
# Holomorphic tangent images for integrable quotient operators

The induced endomorphism used in the pseudo-holomorphic immersion
equation supplies all the charts, including the holomorphic frames
of the quotient bundle.
-/

noncomputable section
open Filter Set NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open scoped Manifold ContDiff Topology

namespace NonlinearBKNMorphism.Subfibrations

open Graphs Graphs.ComplexCoordinates Adapted

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {D : Type d} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [IsScalarTower ℝ ℂ D] {T : Type t} [TopologicalSpace T] [ChartedSpace D T]

open ComplexFiberBundle.Geometry.DolbeaultOperators

namespace ImmersedFamily

variable [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,D) 1 T]
    {dbar : QuotientDbar P} (F : ImmersedFamily (dolbeaultJ P dbar) D T)

local instance realFinite : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
local notation "K₀" => RankModel ℂ (Module.finrank ℂ D - Module.finrank ℂ B)
local notation "N₀" => RankModel ℂ (Module.finrank ℂ (Model (B × V)) - Module.finrank ℂ D)

theorem flag_of_nijenhuis (hn : NijenhuisZero (dolbeaultJ P dbar).endomorphism)
    (hu : ∀ t v, F.du t (Complex.I • v) = (dolbeaultJ P dbar).J (F.u t) (F.du t v)) :
    ∃ C : F.HolomorphicFlag K₀ N₀,
      ContMDiffVectorBundle ∞ (K₀ × N₀) C.ambient.core.Fiber 𝓘(ℂ,D) ∧
      ContMDiffVectorBundle ∞ K₀ C.relative.core.Fiber 𝓘(ℂ,D) ∧
      ContMDiffVectorBundle ∞ N₀ C.quotient.core.Fiber 𝓘(ℂ,D) := by
  obtain ⟨A,_⟩ := (DolbeaultModel.atlas_iff P dbar).mp hn
  obtain ⟨C⟩ := F.holomorphic_flag A hu
  exact ⟨C,C.holomorphic_bundles⟩

end ImmersedFamily
end NonlinearBKNMorphism.Subfibrations
