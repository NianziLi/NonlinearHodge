import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatQuotientCompactness

/-!
# Equivariant harmonic limits of heat slices

Local compactness step of Li–Sheng, Theorem 5.16, source line 1986.
For the application take X to be the universal cover with its lifted
Riemannian metric and Γ to be its deck group. The proof works with
any connected second countable Riemannian source. The Euclidean
model spaces only specify coordinates. The source metric and the
symmetric space metric vary with their base points.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent LocalCompactness

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [ConnectedSpace X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
    {σ : Measure X} {g : X → Bil E}
    {Γ : Type*} [Group Γ] [MulAction Γ X]

/-- Construct the symmetric-space geometry on G/K and prove local
first-derivative convergence modulo the centralizer, smoothness,
equivariance and the vanishing trace equation for the limiting map. -/
theorem equivariantHeatSliceCompactness
    (hg : IsSmoothRiemannianMetric E g) (hσ : IsRiemannianVolume σ g)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [InnerProductSpace ℝ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G] [ChartedSpace B G]
    [LieGroup 𝓘(ℂ,B) ∞ G] [IsTopologicalGroup G]
    (hG : IsComplexReductive B G) (K : Subgroup G) [ChartedSpace V K]
    [LieGroup 𝓘(ℝ,V) ∞ K] [CompactSpace K]
    (hi : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,B) ∞ K.subtype)
    (hsplit : Function.Bijective (fun z : V × V =>
      differential V B K.subtype z.1 + Complex.I • differential V B K.subtype z.2))
    (ρ : Γ →* G)
    (red : ReductiveLieSubgroup (cartanExpChart hG).choose
      (groupZariskiClosure (cartanExpChart hG).choose (Set.range ρ))) :
    SimplyConnectedSpace (G ⧸ K) ∧ ∃ (W : Submodule ℝ B) (a : ChartedSpace W (G ⧸ K)),
      letI := a
      ∃ hman : IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K),
      letI := hman
      ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K) ∧
      SmoothQuotientSections B K W ∧
      ∃ h, IsSmoothRiemannianMetric W h ∧
        (∀ (b : G) (r : G ⧸ K) (v w : W),
          h (b • r) (chartDifferential W W (fun p : G ⧸ K => b • p) r v)
            (chartDifferential W W (fun p : G ⧸ K => b • p) r w) = h r v w) ∧
        Hadamard.GeodesicallyComplete h ∧ Hadamard.NPC h ∧
        ∀ (u : ℕ → X × ℝ → G ⧸ K) (e q : ℕ → X × ℝ → ℝ),
        (∀ j, MetricHeatFlow g h (u j) (e j) (q j)) →
        (∀ j (γ : Γ) x t, t ∈ Ioo (-1:ℝ) 1 → u j (γ • x,t) = ρ γ • u j (x,t)) →
        (∀ U : Set X, IsOpen U → IsCompact (closure U) → ∀ j,
          IntegrableOn (e j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume) ∧
          IntegrableOn (q j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume)) →
        (∀ U : Set X, IsOpen U → IsCompact (closure U) →
          ∃ C : ℝ, ∀ j, localIntegral σ U (e j) ≤ C) →
        (∀ U : Set X, IsOpen U → IsCompact (closure U) →
          Tendsto (fun j => localIntegral σ U (q j)) atTop (𝓝 0)) →
        ∃ z : ℕ → G, (∀ n, z n ∈ Subgroup.centralizer (Set.range ρ)) ∧
          ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ v : X → G ⧸ K,
            (∀ p : X, C1Near (chartAt E p) (chartAt W (v p)) (chartAt E p p)
              (fun n x => z (s n) • u (s n) (x,0)) v) ∧
            ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ v ∧
            (∀ (γ : Γ) x, v (γ • x) = ρ γ • v x) ∧
            ∀ p : X, metricTension hg h v p = 0 := by
  have : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  obtain ⟨hsc,W,a,hm,hπ,hs,h,hr,hinv,hc,hn⟩ := invariantHadamardQuotient V hG K hi hsplit
  exact ⟨hsc,W,a,hm,hπ,hs,h,hr,hinv,hc,hn,
    fixedQuotientHeatCompactness hg hσ V hG K hi hsplit ρ red W hπ hs h hr hinv hc hn⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
