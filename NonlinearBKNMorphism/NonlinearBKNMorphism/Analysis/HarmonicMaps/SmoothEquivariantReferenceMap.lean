import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantHadamardQuotient
import NonlinearBKNMorphism.Analysis.HarmonicMaps.EquivariantOrbitBarycenter

/-!
# An equivariant initial map for Theorem 5.16

The proof works for every representation of the deck group. The geometry
of the action on the fiber is used only to obtain the compact real form.
A single equivariant map has local smooth lifts through the coset projection,
hence is smooth in every smooth quotient atlas.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
namespace ComplexFiberBundle.Analysis.HarmonicMaps

universe u

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

theorem smoothEquivariantReferenceMap
    {S : ComplexManifold.{u}} [FiniteDimensional ℂ S.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier]
    [T2Space S.carrier] [SigmaCompactSpace S.carrier] [PathConnectedSpace S.carrier]
    {Y : Type u} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    {π : Y → S.carrier} (cover : IsCoveringMap π)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G] [IsTopologicalGroup G]
    (hG : IsComplexReductive E G) (K : Subgroup G) [ChartedSpace X K]
    [LieGroup 𝓘(ℝ,X) ∞ K] [CompactSpace K]
    (hi : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ K.subtype)
    (hsplit : Function.Bijective (fun z : X × X =>
      differential X E K.subtype z.1 + Complex.I • differential X E K.subtype z.2))
    (ρ : deckGroup π →* G) :
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : ChartedSpace S.model Y := liftedChartedSpace (S := S) cover.isLocalHomeomorph
    ∃ u₀ : Y → G ⧸ K, (∀ (d : deckGroup π) (y : Y), u₀ (d • y) = ρ d • u₀ y) ∧
      (∀ y, ∃ f : Y → G, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,E) ∞ f y ∧
        ∀ᶠ v in 𝓝 y, (QuotientGroup.mk (f v) : G ⧸ K) = u₀ v) ∧
      ∀ (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
        [ChartedSpace B (G ⧸ K)],
        ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ (QuotientGroup.mk : G → G ⧸ K) →
        ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,B) ∞ u₀ := by
  exact equivariantMapWithLocalLifts (S := S) cover K
    (invariantHadamardQuotient X hG K hi hsplit) ρ

end ComplexFiberBundle.Analysis.HarmonicMaps
end
