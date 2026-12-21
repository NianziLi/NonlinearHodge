import NonlinearBKNMorphism.Geometry.HarmonicMetrics.CentralizerFixedClass
import NonlinearBKNMorphism.Analysis.HarmonicMaps.DissipatingFlowNormedGroup

/-!
# Compactness and harmonic limits under the fixed-class hypothesis

These are the image-bound, quotient and limiting arguments of HeatImageBounds
and DissipatingFlowNormedGroup using the centralizer estimate for fixed classes.
-/

noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open ComplexFiberBundle.Algebra.LieGroups.Ray
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open private compactDistances from NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatImageBounds
open CompactRealFormMetricDescent ImageBounds Hadamard.GeodesicallyComplete

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {g : X → Bil E} {h' : Y → Bil F}

variable {G B V Γ : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [ConnectedSpace X]

omit [FiniteDimensional ℝ F] in
/-- The centralizer normalization for the genuine metric slice norms.
The same sequence of group elements works on every compact source set. -/
theorem heatImageBoundsFixedClass [Group Γ] [MulAction Γ X]
    (c : ExpChart G B) (K : Subgroup G)
    [ChartedSpace F (G ⧸ K)] [IsManifold 𝓘(ℝ,F) ∞ (G ⧸ K)]
    (h : TangentMetric c K V) (m : ImageBounds.CartanMetric c K h) (ρ : Γ →* G)
    (red : FixedClasses c ρ)
    {h' : G ⧸ K → Bil F} (hg : IsSmoothRiemannianMetric E g)
    (hh : IsSmoothRiemannianMetric F h')
    (hd : m.d = Hadamard.GeodesicallyComplete.distance h')
    (w : ℕ → X → G ⧸ K)
    (hs : ∀ j, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (w j))
    (heq : ∀ n (γ : Γ) x, w n (γ • x) = ρ γ • w n x)
    (hb : ∀ A : Set X, A.Nonempty → IsCompact A →
      ∃ R : ℝ, ∀ j x, x ∈ A → (metricSliceNorms hg h' (w j) x).1 ≤ R) :
    ∃ z : ℕ → G, (∀ n, z n ∈ Subgroup.centralizer (Set.range ρ)) ∧
      ∀ A : Set X, A.Nonempty → IsCompact A →
        IsCompact (closure (⋃ n, (fun y => z n • w n y) '' A)) := by
  classical
  let x₀ : X := Classical.choice (inferInstance : Nonempty X)
  have loc : ∀ x, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∀ n, m.d (w n x) (w n y) ≤ R := by
    rw [hd]
    exact sliceLocalOscillation hg hh w hs hb
  have distBound := compactDistances m w x₀ loc
  have displacements (γ : Γ) :
      ∃ R : ℝ, ∀ n : ℕ, m.d (w n x₀) (ρ γ • w n x₀) ≤ R := by
    obtain ⟨R,hR⟩ := distBound {γ • x₀} isCompact_singleton
    refine ⟨R,?_⟩
    intro n
    rw [← heq n γ x₀]
    exact hR _ (Set.mem_singleton _) n
  obtain ⟨z,hz,hbase⟩ := displacementCompactnessFixedClass
    c K m.compactK m.span m.direct h ρ red m.d m.symmetric m.triangle
    m.invariant m.radial (fun n => w n x₀) displacements
  refine ⟨z,hz,?_⟩
  intro D _ hD
  obtain ⟨R,hR⟩ := distBound D hD
  let v : ℕ → G ⧸ K := fun n => z n • w n x₀
  let o : G ⧸ K := QuotientGroup.mk (1 : G)
  have hv (n : ℕ) : v n ∈ closure (Set.range v) :=
    subset_closure (Set.mem_range_self n)
  obtain ⟨q,_,hmax⟩ := hbase.exists_isMaxOn ⟨v 0,hv 0⟩ m.radiusContinuous.continuousOn
  refine (m.compactRadius (m.d o q + R)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isClosed_le m.radiusContinuous continuous_const))
  intro y hy
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
  obtain ⟨x,hx,rfl⟩ := hn
  change m.d o (z n • w n x) ≤ m.d o q + R
  refine (m.triangle o (z n • w n x₀) (z n • w n x)).trans ?_
  rw [m.invariant]
  exact add_le_add (hmax (hv n)) (hR x hx n)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
open CompactRealFormMetricDescent LocalCompactness

set_option maxHeartbeats 2400000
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
theorem quotientCompactnessFixedClass
    (hg : IsSmoothRiemannianMetric E g) (hσ : IsRiemannianVolume σ g)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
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
    (red : FixedClasses (cartanExpChart hG).choose ρ)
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
  obtain ⟨z,hz,hcompact⟩ := heatImageBoundsFixedClass (cartanExpChart hG).choose K t m ρ red hg hm hd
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


/-- Dissipation implies convergence along a subsequence on the actual
quotient, without any Euclidean norm requirement on the group. -/
theorem flowLimitFixedClass
    (hg : IsSmoothRiemannianMetric E g) (hσ : IsRiemannianVolume σ g)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B]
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
    (red : FixedClasses (cartanExpChart hG).choose ρ)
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
  have B := quotientCompactnessFixedClass hg hσ V hG K hi hsplit ρ red W hπ hs h hm
    hinv C hn U (shiftedDensity π e) (shiftedDensity π q) H' E'
    (fun _ _ hU => (hd.shiftedEstimates hp hl hU).1)
    (fun _ _ hU => (hd.shiftedEstimates hp hl hU).2.1)
    (fun _ _ hU => (hd.shiftedEstimates hp hl hU).2.2)
  simpa only [U,zero_add] using B

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
