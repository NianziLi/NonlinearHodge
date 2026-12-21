import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatShiftedControl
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

theorem limitOfDissipatingFlow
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

    {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν] [SFinite σ]
    {π : X → S} (hp : Measurable π) (hl : LocalSheetBound π σ ν)
    (u : X × ℝ → G ⧸ K) (e q : S × ℝ → ℝ)
    (H : ∀ r : ℝ, 1 < r →
      MetricHeatFlow g h (fun z => u (z.1,z.2+r))
        (fun z => e (π z.1,z.2+r)) (fun z => q (π z.1,z.2+r)))
    (heq : ∀ (γ : Γ) x t, 0 < t → u (γ • x,t) = ρ γ • u (x,t))
    (hd : Dissipation ν e q) :
    ∃ z : ℕ → G, (∀ n, z n ∈ Subgroup.centralizer (Set.range ρ)) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ v : X → G ⧸ K,
        (∀ p : X, C1Near (chartAt E p) (chartAt W (v p)) (chartAt E p p)
          (fun n x => z (s n) • u (x,(s n : ℝ)+2)) v) ∧
        ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ v ∧
        (∀ (γ : Γ) x, v (γ • x) = ρ γ • v x) ∧
        ∀ p : X, metricTension hg h v p = 0 := by
  let U := fun (j : ℕ) (z : X × ℝ) => u (z.1,z.2+(j+2:ℝ))
  have H' (j : ℕ) : MetricHeatFlow g h (U j) (shiftedDensity π e j) (shiftedDensity π q j) :=
    H (j+2) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have E' (j : ℕ) (γ : Γ) x (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
      U j (γ • x,t) = ρ γ • U j (x,t) :=
    heq γ x (t+(j+2:ℝ)) (by linarith [ht.1,Nat.cast_nonneg (α := ℝ) j])
  have B := fixedQuotientHeatCompactness hg hσ V hG K hi hsplit ρ red W hπ hs h hm
    hinv C hn U (shiftedDensity π e) (shiftedDensity π q) H' E'
    (fun _ _ hU => (hd.shiftedEstimates hp hl hU).1)
    (fun _ _ hU => (hd.shiftedEstimates hp hl hU).2.1)
    (fun _ _ hU => (hd.shiftedEstimates hp hl hU).2.2)
  simpa only [U,zero_add] using B

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
