import NonlinearBKNMorphism.Geometry.Mabuchi.CompactOrbitStabilizer
import NonlinearBKNMorphism.Geometry.Mabuchi.TotallyGeodesicOrbitContraction
import NonlinearBKNMorphism.Geometry.Mabuchi.MaximalCompactOvergroup
import NonlinearBKNMorphism.Algebra.LieTheory.ContractibleQuotientForcesMaximality

noncomputable section

open Set
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Algebra.LieGroups

namespace ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open Orbit Orbit.LieChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E G] [IsManifold 𝓘(ℂ,E) ∞ G]

/-- The Lie algebra is the intrinsic tangent set in the chart at the identity.
Its imaginary subspace is the image under multiplication by i. -/
def CompactRealForm (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [ChartedSpace V G] (K : Subgroup G) : Prop :=
  IsCompact (K : Set G) ∧ ∃ l : Submodule ℝ V,
    (l : Set V) = subgroupLie V G K ∧ Disjoint l (imaginary l) ∧ l ⊔ imaginary l = ⊤

theorem realForm_of_contraction (hG : IsComplexReductive E G) (K : Subgroup G)
    (hk : IsCompact (K : Set G)) [ContractibleSpace (G ⧸ K)] :
    IsMaximalCompact K ∧ CompactRealForm E K := by
  obtain ⟨L,hKL,hL⟩ := maximalCompactOvergroup hG K hk
  obtain rfl := contractibleQuotientForcesMaximality hG K hk L hL hKL
  obtain ⟨e,_,_,hLie,hd,ht,_⟩ := (cartanCoordinatesOnCosets hG K hL).2
  exact ⟨hL,hk,compactLie e K hk,hLie,hd,ht⟩

variable {P : LieChart G E} {n : ℕ} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (Coord n) Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [LieGroup 𝓘(ℝ,E) ∞ G] [FiniteDimensional ℝ E]

theorem realFormFromPresentation
    (hG : IsComplexReductive E G)
    (A : HolAction P n Y) {Ω : Forms n Y} (hΩ : Kahler Ω)
    (hatlas : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ G)
    (p : OrbitPresentation A Ω)
    (ht : letI := p.charts; SegmentComparison.IsTotallyGeodesicOrbit A hΩ p.g) :
    IsMaximalCompact (A.stabilizer Ω) ∧ CompactRealForm E (A.stabilizer Ω) := by
  let := contraction_of_presentedOrbit A hΩ hatlas p ht
  exact realForm_of_contraction hG _ (A.stabilizer_isCompact hΩ)

/-- Proposition 5.28, with the stabilizer taken in the acting group. -/
theorem realFormFromGeodesicity
    (hG : IsComplexReductive E G)
    (A : HolAction P n Y) {Ω : Forms n Y} (hΩ : Kahler Ω)
    (hatlas : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ G)
    (ht : TotallyGeodesicOrbit A hΩ hatlas) :
    IsMaximalCompact (A.stabilizer Ω) ∧ CompactRealForm E (A.stabilizer Ω) := by
  let := totallyGeodesicOrbitContraction A hΩ hatlas ht
  exact realForm_of_contraction hG _ (A.stabilizer_isCompact hΩ)

end ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
end
