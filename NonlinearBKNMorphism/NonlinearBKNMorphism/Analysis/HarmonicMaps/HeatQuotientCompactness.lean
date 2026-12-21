import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatNormalizedLimit
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatImageBounds
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatRadialMetric
import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatIsometryAction

/-!
# Compactness of heat slices for a fixed symmetric-space metric

Obtain the radial distance law and the displacement bounds before making
any translations. A single centralizing element is chosen for each index,
independently of the compact set. Translating the entire flow preserves
both scalar densities, so the same estimates apply in every target chart.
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

/-- Compactness modulo the centralizer, using the actual invariant
metric on the quotient and its global Riemannian distance. -/
theorem fixedQuotientHeatCompactness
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
      (groupZariskiClosure (cartanExpChart hG).choose (Set.range ρ)))
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [ChartedSpace W (G ⧸ K)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ K)]
    [SimplyConnectedSpace (G ⧸ K)]
    (hπ : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G → G ⧸ K))
    (hs : SmoothQuotientSections B K W)
    (h : G ⧸ K → Bil W) (hm : IsSmoothRiemannianMetric W h)
    (hinv : ∀ (b : G) (r : G ⧸ K) (v w : W),
          h (b • r) (chartDifferential W W (fun p : G ⧸ K => b • p) r v)
            (chartDifferential W W (fun p : G ⧸ K => b • p) r w) = h r v w)
    (C : Hadamard.GeodesicallyComplete h) (hn : Hadamard.NPC h)
    (u : ℕ → X × ℝ → G ⧸ K) (e q : ℕ → X × ℝ → ℝ)
    (H : ∀ j, MetricHeatFlow g h (u j) (e j) (q j))
    (heq : ∀ j (γ : Γ) x t, t ∈ Ioo (-1:ℝ) 1 → u j (γ • x,t) = ρ γ • u j (x,t))
    (hint : ∀ U : Set X, IsOpen U → IsCompact (closure U) → ∀ j,
      IntegrableOn (e j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume) ∧
      IntegrableOn (q j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume))
    (hbd : ∀ U : Set X, IsOpen U → IsCompact (closure U) →
      ∃ C : ℝ, ∀ j, localIntegral σ U (e j) ≤ C)
    (hdis : ∀ U : Set X, IsOpen U → IsCompact (closure U) →
      Tendsto (fun j => localIntegral σ U (q j)) atTop (𝓝 0)) :
    ∃ z : ℕ → G, (∀ n, z n ∈ Subgroup.centralizer (Set.range ρ)) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ v : X → G ⧸ K,
        (∀ p : X, C1Near (chartAt E p) (chartAt W (v p)) (chartAt E p p)
          (fun n x => z (s n) • u (s n) (x,0)) v) ∧
        ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ v ∧
        (∀ (γ : Γ) x, v (γ • x) = ρ γ • v x) ∧
        ∀ p : X, metricTension hg h v p = 0 := by
  have : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
  have hk : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have : IsClosed (K : Set G) := hk.isClosed
  have : T2Space (G ⧸ K) := inferInstance
  have hJ := quotientFrame_bijective V B K W hi hsplit hπ hs
  obtain ⟨U,nu,iu,t,m,hd⟩ := cartanMetricOfQuotient V hG K hi hsplit W hπ hs h hm hinv hJ C hn
  obtain ⟨hb,hctl⟩ := sliceControl_of_heat hg hσ hn H hint hbd hdis
  have he (n : ℕ) (γ : Γ) (x : X) :
      timeZero (u n) (γ • x) = ρ γ • timeZero (u n) x := heq n γ x 0 (by norm_num)
  obtain ⟨z,hz,hcompact⟩ := heatImageBounds (cartanExpChart hG).choose K t m ρ red hg hm hd
    (fun n => timeZero (u n)) (fun n => (H n).timeZero_smooth) he hb
  let w := fun (n : ℕ) (p : X × ℝ) => z n • u n p
  have hw (n : ℕ) : MetricHeatFlow g h (w n) (e n) (q n) :=
    (H n).isometry hm (quotientLeft_smooth B K W hπ hs (z n)) (hinv (z n))
  have hwq (n : ℕ) (γ : Γ) (x : X) :
      timeZero (w n) (γ • x) = ρ γ • timeZero (w n) x := by
    have comm : z n * ρ γ = ρ γ * z n := by
      have hc := (Subgroup.mem_centralizer_iff.mp (hz n)) (ρ γ) ⟨γ,rfl⟩
      exact hc.symm
    change z n • timeZero (u n) (γ • x) = ρ γ • (z n • timeZero (u n) x)
    rw [he,← mul_smul,comm,mul_smul]
  exact ⟨z,hz,compactNormalizedSlices hg hm ρ hw hwq hcompact hctl⟩

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
