import NonlinearBKNMorphism.Geometry.Subfibrations.InfiniteSheets
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledAtlasFrame

/-!
# An infinite holomorphic covering of a compact complex curve

The universal covering of the square elliptic curve has connected,
noncompact source. All its fibers are infinite discrete sets. Each
component over a small disk nevertheless maps homeomorphically onto
the disk, which gives exactly Definition 5.1(b).
-/

noncomputable section
open Set
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square
namespace NonlinearBKNMorphism.Subfibrations.InfiniteSheets
open Examples

local notation "J" => 𝓘(ℂ,ℂ)

theorem quotient_covering : IsCoveringMap Square.π :=
  Square.covering.isCoveringMap Square.π Square.lattice

theorem infinite_fiber (s : Square.Torus) : (Square.π ⁻¹' {s}).Infinite := by
  obtain ⟨z,hz⟩ := Square.covering.surjective s
  have hi : Function.Injective (fun n : ℤ => z + (n : ℂ)) := by
    intro m n h
    exact Int.cast_injective (add_left_cancel h)
  refine (infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n,rfl⟩
  have hn : (n : ℂ) ∈ Square.lattice :=
    (Square.lattice_iff _).mpr ⟨⟨n,by simp⟩,⟨0,by simp⟩⟩
  exact (Polarized.Jumping.Ruled.projection_add hn z).trans hz

theorem discrete_fiber (s : Square.Torus) : IsDiscrete (Square.π ⁻¹' {s}) :=
  isDiscrete_iff_discreteTopology.mpr (quotient_covering s).discreteTopology_fiber

theorem not_proper : ¬ IsProperMap Square.π := by
  intro h
  exact infinite_fiber 0 ((h.isCompact_preimage isCompact_singleton).finite (discrete_fiber 0))

theorem infinite_sheets (s : Square.Torus) :
    ∃ V : Set Square.Torus, IsOpen V ∧ s ∈ V ∧ IsConnected V ∧ Infinite (Sheets Square.π V) ∧
      ∀ c : Sheets Square.π V, IsHomeomorph (sheetProjection c) := by
  have : LocallyConnectedSpace Square.Torus := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨V,ho,hs,hc,h⟩ := homeomorph_sheets_of_covering quotient_covering s
  have : Infinite ↥(Square.π ⁻¹' {s}) := infinite_coe_iff.mpr (infinite_fiber s)
  exact ⟨V,ho,hs,hc,Infinite.of_injective _ (fiberEquivSheets hs h).injective,h⟩

/-- Remark 5.2(ii), realized by the universal covering of the square torus. -/
theorem torus_example :
    ConnectedSpace Square.Torus ∧ CompactSpace Square.Torus ∧
    ConnectedSpace ℂ ∧ NoncompactSpace ℂ ∧
    ContMDiff J J ∞ Square.π ∧ Function.Surjective Square.π ∧
    IsCoveringMap Square.π ∧
    (∀ s : Square.Torus, IsDiscrete (Square.π ⁻¹' {s}) ∧ (Square.π ⁻¹' {s}).Infinite) ∧
    LocallySemiFinite Square.π ∧ ¬ IsProperMap Square.π := by
  have : LocallyConnectedSpace Square.Torus := ChartedSpace.locallyConnectedSpace ℂ _
  exact ⟨Square.covering.surjective.connectedSpace Square.covering.continuous,
    Square.compact, inferInstance, inferInstance, Polarized.Jumping.Ruled.projection_hol,
    Square.covering.surjective, quotient_covering, fun s => ⟨discrete_fiber s,infinite_fiber s⟩,
    locallySemiFinite_of_covering quotient_covering, not_proper⟩

end NonlinearBKNMorphism.Subfibrations.InfiniteSheets
