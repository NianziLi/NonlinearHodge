import ComplexFiberBundle.Geometry.HodgeVariation.MovingCartanRays
import ComplexFiberBundle.Analysis.HarmonicMaps.DissipatingFlowNormedGroup

noncomputable section
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Algebra.LieGroups.Ray
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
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


open private compactDistances from ComplexFiberBundle.Analysis.HarmonicMaps.HeatImageBounds
open private chartLimit from ComplexFiberBundle.Analysis.HarmonicMaps.VanishingTensionLimitRegularity

/-- Heat slices with varying monodromy retain compact images when the
limiting monodromy is irreducible. No translations of the slices are
needed, so the limit is equivariant for the specified representation. -/
theorem movingIrreducibleHeatCompactness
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
    (ss : SemisimpleGroup G) (L : LieCharts G)
    (hl : CompatibleExponential (cartanExpChart hG).choose L)
    (irred : ∀ χ : ℂ → G, Cocharacter L χ → (∃ g, ¬ InParabolic χ g) →
      ¬ ∀ γ, InParabolic χ (ρ γ))
    (τ : ℕ → Γ →* G) (conv : ∀ γ, Tendsto (fun n => τ n γ) atTop (𝓝 (ρ γ)))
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
    (heq : ∀ j (γ : Γ) x t, t ∈ Ioo (-1:ℝ) 1 → u j (γ • x,t) = τ j γ • u j (x,t))
    (hint : ∀ U : Set X, IsOpen U → IsCompact (closure U) → ∀ j,
      IntegrableOn (e j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume) ∧
      IntegrableOn (q j) (U ×ˢ Ioo (-1:ℝ) 1) (σ.prod volume))
    (hbd : ∀ U : Set X, IsOpen U → IsCompact (closure U) →
      ∃ C : ℝ, ∀ j, localIntegral σ U (e j) ≤ C)
    (hdis : ∀ U : Set X, IsOpen U → IsCompact (closure U) →
      Tendsto (fun j => localIntegral σ U (q j)) atTop (𝓝 0)) :
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ v : X → G ⧸ K,
        (∀ p : X, C1Near (chartAt E p) (chartAt W (v p)) (chartAt E p p)
          (fun n x => u (s n) (x,0)) v) ∧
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

  let w := fun n => timeZero (u n)
  have he (n : ℕ) (γ : Γ) (x : X) :
      w n (γ • x) = τ n γ • w n x := heq n γ x 0 (by norm_num)
  have loc : ∀ x, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∀ n, m.d (w n x) (w n y) ≤ R := by
    rw [hd]
    exact sliceLocalOscillation hg hm w (fun n => (H n).timeZero_smooth) hb
  let x₀ := Classical.choice (inferInstance : Nonempty X)
  have distBound := compactDistances m w x₀ loc
  have lift (n : ℕ) : ∃ a : G, QuotientGroup.mk a = w n x₀ := Quotient.exists_rep (w n x₀)
  choose a ha using lift
  have displacements (γ : Γ) :
      ∃ R : ℝ, ∀ n, m.gauge.F ((a n)⁻¹ * τ n γ * a n) ≤ R := by
    obtain ⟨R,hR⟩ := distBound {γ • x₀} isCompact_singleton
    refine ⟨R,?_⟩
    intro n
    have hh := hR _ (Set.mem_singleton _) n
    rw [he,← ha n,ImageBounds.CartanMetric.act_mk,m.move,← mul_assoc] at hh
    exact hh
  obtain ⟨M,hM⟩ := m.gauge.irreducibleBound ss L hl ρ irred τ conv a displacements
  let o : G ⧸ K := QuotientGroup.mk (1 : G)
  have hc (D : Set X) (_ : D.Nonempty) (hD : IsCompact D) :
      IsCompact (closure (⋃ n, w n '' D)) := by
    obtain ⟨R,hR⟩ := distBound D hD
    refine (m.compactRadius (M + R)).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_le m.radiusContinuous continuous_const))
    intro y hy
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
    obtain ⟨x,hx,rfl⟩ := hn
    have hr : m.d o (w n x₀) ≤ M := by rw [← ha n]; exact hM n
    exact (m.triangle o (w n x₀) (w n x)).trans (add_le_add hr (hR x hx n))
  -- Use only the local compactness and elliptic regularity of the fixed
  -- action theorem. Equivariance for the moving action is proved below.
  let : MulAction Unit X := {
    smul := fun _ x => x
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  have trivialAction (j : ℕ) (δ : Unit) (x : X) :
      w j (δ • x) = (1 : Unit →* G) δ • w j x := (one_smul G (w j x)).symm
  obtain ⟨s,hs,v,hv,hr,_,ht⟩ :=
    compactNormalizedSlices hg hm (1 : Unit →* G) H trivialAction hc hctl
  refine ⟨s,hs,v,hv,hr,?_,ht⟩
  have point (x : X) : Tendsto (fun n => w (s n) x) atTop (𝓝 (v x)) :=
    chartLimit (mem_chart_source E x) (mem_chart_source W (v x)) (hv x)
  intro γ x
  have hlim := ((conv γ).comp hs.tendsto_atTop).smul (point x)
  exact tendsto_nhds_unique (point (γ • x))
    (hlim.congr' (Eventually.of_forall fun n => (he (s n) γ x).symm))

/-- Time slices of an equivariant dissipating flow with irreducible
monodromy have a locally C¹ convergent subsequence. -/
theorem irreducibleFlowLimit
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
    (ss : SemisimpleGroup G) (L : LieCharts G)
    (hl : CompatibleExponential (cartanExpChart hG).choose L)
    (irred : ∀ χ : ℂ → G, Cocharacter L χ → (∃ g, ¬ InParabolic χ g) →
      ¬ ∀ γ, InParabolic χ (ρ γ))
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
    {π : X → S} (hp : Measurable π) (hlocal : LocalSheetBound π σ ν)
    (u : X × ℝ → G ⧸ K) (e q : S × ℝ → ℝ)
    (H : ∀ r : ℝ, 1 < r →
      MetricHeatFlow g h (fun z => u (z.1,z.2+r))
        (fun z => e (π z.1,z.2+r)) (fun z => q (π z.1,z.2+r)))
    (heq : ∀ (γ : Γ) x t, 0 < t → u (γ • x,t) = ρ γ • u (x,t))
    (hd : Dissipation ν e q) :
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ v : X → G ⧸ K,
        (∀ p : X, C1Near (chartAt E p) (chartAt W (v p)) (chartAt E p p)
          (fun n x => u (x,(s n : ℝ)+2)) v) ∧
        ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ v ∧
        (∀ (γ : Γ) x, v (γ • x) = ρ γ • v x) ∧
        ∀ p : X, metricTension hg h v p = 0 := by
  let U := fun (j : ℕ) (z : X × ℝ) => u (z.1,z.2+(j+2:ℝ))
  have H' (j : ℕ) : MetricHeatFlow g h (U j) (shiftedDensity π e j) (shiftedDensity π q j) :=
    H (j+2) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have E' (j : ℕ) (γ : Γ) x (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
      U j (γ • x,t) = ρ γ • U j (x,t) :=
    heq γ x (t+(j+2:ℝ)) (by linarith [ht.1,Nat.cast_nonneg (α := ℝ) j])
  have B := movingIrreducibleHeatCompactness hg hσ V hG K hi hsplit ρ ss L hl irred
    (fun _ => ρ) (fun _ => tendsto_const_nhds) W hπ hs h hm
    hinv C hn U (shiftedDensity π e) (shiftedDensity π q) H' E'
    (fun _ _ hU => (hd.shiftedEstimates hp hlocal hU).1)
    (fun _ _ hU => (hd.shiftedEstimates hp hlocal hU).2.1)
    (fun _ _ hU => (hd.shiftedEstimates hp hlocal hU).2.2)
  simpa only [U,zero_add] using B

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parabolic
end
