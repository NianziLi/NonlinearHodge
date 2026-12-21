import NonlinearBKNMorphism.Analysis.HarmonicMaps.SmoothWeightedBarycenters
import NonlinearBKNMorphism.Analysis.HarmonicMaps.InvariantRiemannianDistance
import NonlinearBKNMorphism.Geometry.Coverings.DeckPartitionWeights

noncomputable section
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps

open Hadamard Hadamard.GeodesicallyComplete CompactRealFormMetricDescent

universe u

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/-- For *any* isometric action on a Hadamard target, apply the normalized
deck weights of the actual universal covering to the orbit of one point. -/
theorem equivariantOrbitBarycenter
    {S : ComplexManifold.{u}} [FiniteDimensional ℂ S.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier]
    [T2Space S.carrier] [SigmaCompactSpace S.carrier] [PathConnectedSpace S.carrier]
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    {π : X → S.carrier} (cover : IsCoveringMap π)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SimplyConnectedSpace M]
    {g : M → E →L[ℝ] E →L[ℝ] ℝ}
    (C : GeodesicallyComplete g) (h : NPC g)
    {G : Type*} [Group G] [MulAction G M] (ρ : deckGroup π →* G) (o : M)
    (hd : ∀ (a : G) (p q : M), distance g (a • p) (a • q) = distance g p q) :
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : ChartedSpace S.model X := liftedChartedSpace (S := S) cover.isLocalHomeomorph
    ∃ u₀ : X → M, ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,E) ∞ u₀ ∧
      ∀ (d : deckGroup π) (x : X), u₀ (d • x) = ρ d • u₀ x := by
  let : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  let : ChartedSpace S.model X := liftedChartedSpace (S := S) cover.isLocalHomeomorph
  obtain ⟨w,hw,hf,ha,hs,hcov⟩ :=
    NzLean.NonlinearHarmonicMetrics.existsDeckPartitionWeights (S := S) cover
  obtain ⟨b,hb,_,_,he⟩ :=
    C.smoothWeightedBarycenters h (fun i => ρ i • o) w hw hf ha hs
  refine ⟨b,hb,fun d x => ?_⟩
  exact he (d • x) x (Equiv.mulLeft d) (MulAction.toPerm (ρ d)) (hd (ρ d))
    (fun i => hcov d i x) (fun i => by
      change ρ (d * i) • o = ρ d • ρ i • o
      rw [map_mul,mul_smul])

/-- The quotient version uses the left-invariant differential metric and
the actual smooth local sections of the quotient map. -/
theorem equivariantMapOfQuotientMetric
    {S : ComplexManifold.{u}} [FiniteDimensional ℂ S.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier]
    [T2Space S.carrier] [SigmaCompactSpace S.carrier] [PathConnectedSpace S.carrier]
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    {π : X → S.carrier} (cover : IsCoveringMap π)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℂ,E) ∞ G] (K : Subgroup G)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (G ⧸ K)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K)]
    [T2Space (G ⧸ K)] [SimplyConnectedSpace (G ⧸ K)]
    (hπ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K))
    (hs : SmoothQuotientSections E K W)
    {g : (G ⧸ K) → W →L[ℝ] W →L[ℝ] ℝ}
    (C : GeodesicallyComplete g) (h : NPC g)
    (hinv : ∀ (a : G) (q : G ⧸ K) (v w : W),
      g (a • q) (chartDifferential W W (fun z : G ⧸ K => a • z) q v)
        (chartDifferential W W (fun z : G ⧸ K => a • z) q w) = g q v w)
    (ρ : deckGroup π →* G) :
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : ChartedSpace S.model X := liftedChartedSpace (S := S) cover.isLocalHomeomorph
    ∃ u₀ : X → G ⧸ K, ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,W) ∞ u₀ ∧
      ∀ (d : deckGroup π) (x : X), u₀ (d • x) = ρ d • u₀ x := by
  exact equivariantOrbitBarycenter (S := S) cover C h ρ (QuotientGroup.mk (1:G))
    (distance_smul_eq (quotientLeft_smooth E K W hπ hs) hinv)

end ComplexFiberBundle.Analysis.HarmonicMaps
end

open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open scoped Manifold ContDiff
namespace ComplexFiberBundle.Analysis.HarmonicMaps
open Hadamard Hadamard.GeodesicallyComplete CompactRealFormMetricDescent



set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

theorem compactCosetsHausdorff {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] (K : Subgroup G) [CompactSpace K] : T2Space (G ⧸ K) := by
  have hc : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hp : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ K) :=
    QuotientGroup.isOpenQuotientMap_mk
  rw [t2_iff_isClosed_diagonal,← (hp.prodMap hp).isQuotientMap.isCoinducing.isClosed_preimage]
  have he : Prod.map (QuotientGroup.mk : G → G ⧸ K) (QuotientGroup.mk : G → G ⧸ K)
      ⁻¹' (Set.diagonal (G ⧸ K)) =
      (fun z : G × G => z.1⁻¹ * z.2) ⁻¹' (K : Set G) := by
    ext z
    exact QuotientGroup.eq
  rw [he]
  exact hc.isClosed.preimage (continuous_fst.inv.mul continuous_snd)

/-- Apply the complete geometric conclusion for the quotient with its supplied atlas. -/
theorem equivariantMapOfHadamardData
    {S : ComplexManifold.{u}} [FiniteDimensional ℂ S.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier]
    [T2Space S.carrier] [SigmaCompactSpace S.carrier] [PathConnectedSpace S.carrier]
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    {π : X → S.carrier} (cover : IsCoveringMap π)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsTopologicalGroup G]
    [T2Space G] [LieGroup 𝓘(ℂ,E) ∞ G] (K : Subgroup G) [CompactSpace K]
    (hM : SimplyConnectedSpace (G ⧸ K) ∧ ∃ (W : Submodule ℝ E) (a : ChartedSpace W (G ⧸ K)),
      letI := a
      ∃ hman : IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K),
      letI := hman
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K) ∧
      SmoothQuotientSections E K W ∧
      ∃ h, IsSmoothRiemannianMetric W h ∧
        (∀ (b : G) (q : G ⧸ K) (v w : W),
          h (b • q) (chartDifferential W W (fun p : G ⧸ K => b • p) q v)
            (chartDifferential W W (fun p : G ⧸ K => b • p) q w) = h q v w) ∧
        Hadamard.GeodesicallyComplete h ∧ Hadamard.NPC h)
    (ρ : deckGroup π →* G) :
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : ChartedSpace S.model X := liftedChartedSpace (S := S) cover.isLocalHomeomorph
    ∃ (W : Submodule ℝ E) (a : ChartedSpace W (G ⧸ K)),
      letI := a
      IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K) ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K) ∧
      SmoothQuotientSections E K W ∧
      ∃ u₀ : X → G ⧸ K, ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,W) ∞ u₀ ∧
        ∀ (d : deckGroup π) (x : X), u₀ (d • x) = ρ d • u₀ x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : T2Space (G ⧸ K) := compactCosetsHausdorff K
  obtain ⟨hsc,W,a,hman,hπ,hs,g,_,hinv,C,h⟩ := hM
  refine ⟨W,a,hman,hπ,hs,?_⟩
  exact equivariantMapOfQuotientMetric (S := S) cover K hπ hs C h hinv ρ

open Filter Topology
open scoped Topology
/-- A smooth map into a quotient with local smooth sections has local
smooth lifts. These also witness smoothness in any other quotient atlas. -/
theorem liftAndChangeQuotientAtlas
    {X : Type*} [TopologicalSpace X] {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [ChartedSpace A X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] (K : Subgroup G)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (G ⧸ K)]
    (hs : SmoothQuotientSections E K W)
    {u : X → G ⧸ K} (hu : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,W) ∞ u) :
    (∀ x, ∃ f : X → G, ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,E) ∞ f x ∧
      ∀ᶠ y in 𝓝 x, (QuotientGroup.mk (f y) : G ⧸ K) = u y) ∧
    ∀ (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
      [ChartedSpace B (G ⧸ K)],
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ (QuotientGroup.mk : G → G ⧸ K) →
      ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ u := by
  have hlift (x : X) : ∃ f : X → G, ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,E) ∞ f x ∧
      ∀ᶠ y in 𝓝 x, (QuotientGroup.mk (f y) : G ⧸ K) = u y := by
    obtain ⟨s,hds,hes⟩ := hs (u x)
    exact ⟨s ∘ u,hds.comp _ (hu x),(hu x).continuousAt.eventually hes⟩
  refine ⟨hlift,?_⟩
  intro B _ _ _ hπ x
  obtain ⟨f,hdf,hef⟩ := hlift x
  exact ((hπ _).comp _ hdf).congr_of_eventuallyEq (EventuallyEq.symm hef)


/-- Form independent of the presentation of the smooth quotient. -/
theorem equivariantMapWithLocalLifts
    {S : ComplexManifold.{u}} [FiniteDimensional ℂ S.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier]
    [T2Space S.carrier] [SigmaCompactSpace S.carrier] [PathConnectedSpace S.carrier]
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    {π : X → S.carrier} (cover : IsCoveringMap π)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [IsTopologicalGroup G]
    [T2Space G] [LieGroup 𝓘(ℂ,E) ∞ G] (K : Subgroup G) [CompactSpace K]
    (hM : SimplyConnectedSpace (G ⧸ K) ∧ ∃ (W : Submodule ℝ E) (a : ChartedSpace W (G ⧸ K)),
      letI := a
      ∃ hman : IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K),
      letI := hman
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K) ∧
      SmoothQuotientSections E K W ∧
      ∃ h, IsSmoothRiemannianMetric W h ∧
        (∀ (b : G) (q : G ⧸ K) (v w : W),
          h (b • q) (chartDifferential W W (fun p : G ⧸ K => b • p) q v)
            (chartDifferential W W (fun p : G ⧸ K => b • p) q w) = h q v w) ∧
        Hadamard.GeodesicallyComplete h ∧ Hadamard.NPC h)
    (ρ : deckGroup π →* G) :
    letI : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
    letI : ChartedSpace S.model X := liftedChartedSpace (S := S) cover.isLocalHomeomorph
    ∃ u₀ : X → G ⧸ K, (∀ (d : deckGroup π) (x : X), u₀ (d • x) = ρ d • u₀ x) ∧
      (∀ x, ∃ f : X → G, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,E) ∞ f x ∧
        ∀ᶠ y in 𝓝 x, (QuotientGroup.mk (f y) : G ⧸ K) = u₀ y) ∧
      ∀ (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
        [ChartedSpace B (G ⧸ K)],
        ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,B) ∞ (QuotientGroup.mk : G → G ⧸ K) →
        ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,B) ∞ u₀ := by
  let : NormedSpace ℝ S.model := NormedSpace.restrictScalars ℝ ℂ S.model
  let : ChartedSpace S.model X := liftedChartedSpace (S := S) cover.isLocalHomeomorph
  obtain ⟨W,a,_,_,hs,u,hu,he⟩ := equivariantMapOfHadamardData (S := S) cover K hM ρ
  exact ⟨u,he,liftAndChangeQuotientAtlas K hs hu⟩

end ComplexFiberBundle.Analysis.HarmonicMaps
