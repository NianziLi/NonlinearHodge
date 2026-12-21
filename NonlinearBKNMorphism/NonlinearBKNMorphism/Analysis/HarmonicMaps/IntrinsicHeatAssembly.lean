import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatCompactRealForm
import NonlinearBKNMorphism.Analysis.HarmonicMaps.EquivariantHeatDissipation
import NonlinearBKNMorphism.Analysis.HarmonicMaps.SmoothEquivariantReferenceMap
import NonlinearBKNMorphism.Analysis.HarmonicMaps.DissipatingFlowNormedGroup
import NonlinearBKNMorphism.Analysis.HarmonicMaps.EquivariantHarmonicDescent
import NonlinearBKNMorphism.Analysis.HarmonicMaps.LiftedMetricAndVolume



noncomputable section
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension TopologicalSpace ChartedSpace Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
  (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (pullTwo)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical InSheets flatForm principalForm)
open NzLean.NonlinearHarmonicMetrics.Corollary513
  (metricOrbit metricStabilizer MetricInFrames fiberwiseKahlerOrbitEquivalence)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

open MeasureTheory ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
namespace ComplexFiberBundle.Analysis.HarmonicMaps

open CompactRealFormMetricDescent CartanGeometry HeatFlow HeatFlow.Parabolic

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

universe u

/-- Identify the given deck action with all covering transformations.
The homomorphism uses the original action, including its loop convention. -/
theorem actionEquivalenceForHeat {Γ D B : Type*} [TopologicalSpace D] [TopologicalSpace B]
    [PreconnectedSpace D] [Group Γ] [MulAction Γ D] [ContinuousConstSMul Γ D]
    {π : D → B} (hp : IsCoveringMap π) (d₀ : D)
    (hi : ∀ (γ : Γ) (d : D), π (γ • d) = π d)
    (ht : ∀ a b : D, π b = π a → ∃! γ : Γ, γ • a = b) :
    ∃ e : Γ ≃* deckGroup π, ∀ (γ : Γ) (d : D), e γ • d = γ • d := by
  let j : Γ →* deckGroup π := (MulAction.toPermHom Γ D).codRestrict (deckGroup π)
    (fun γ => ⟨continuous_const_smul γ, continuous_const_smul γ⁻¹, hi γ⟩)
  have hj : Function.Bijective j := by
    constructor
    · intro γ δ h
      have h₀ : γ • d₀ = δ • d₀ := congrArg (fun z : deckGroup π => z • d₀) h
      exact (ht d₀ (δ • d₀) (hi δ d₀)).unique h₀ rfl
    · intro g
      obtain ⟨γ,hγ,_⟩ := ht d₀ (g • d₀) (deckGroup_preserves π g d₀)
      exact ⟨γ,deckGroup_free hp d₀ _ g hγ⟩
  exact ⟨MulEquiv.ofBijective j hj,fun _ _ => rfl⟩

private theorem realModel_agrees (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]
    [r : NormedSpace ℝ B] [IsScalarTower ℝ ℂ B] :
    NormedSpace.restrictScalars ℝ ℂ B = r := by
  apply NormedSpace.ext
  funext t x
  change (algebraMap ℝ ℂ t) • x = t • x
  exact IsScalarTower.algebraMap_smul ℂ t x

variable (S G Y : ComplexManifold.{u})
    [InnerProductSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [FiniteDimensional ℂ S.model] [FiniteDimensional ℝ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier] [T2Space S.carrier]
    [SecondCountableTopology S.carrier] [ConnectedSpace S.carrier]
    [CompactSpace S.carrier]
    [Group G.carrier] [IsTopologicalGroup G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier]
    [ConnectedSpace G.carrier]
    [IsManifold 𝓘(ℂ,Y.model) 1 Y.carrier] [T2Space Y.carrier]
    [SecondCountableTopology Y.carrier]
    [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (s₀ : S.carrier) (ρ : FundamentalGroup S.carrier s₀ →* G.carrier)
    {D : Type u} [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S.carrier s₀) D]
    [ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
    (π : D → S.carrier) (cover : IsCoveringMap π ∧ Function.Surjective π)
    (deck :
      ((∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d) ∧
       (∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S.carrier s₀, γ • a = b)) ∧
      (∃ d₀ : D, π d₀ = s₀ ∧
        ∀ (c : Path s₀ s₀) (d : D),
          (∃ l : Path d₀ d, ∀ t, π (l t) = c t) ↔
            d = (FundamentalGroup.fromPath (X := S.carrier) (x := s₀) ⟦c⟧)⁻¹ • d₀))

variable
    (ωS : {w : S.carrier → (S.model →L[ℝ] S.model →L[ℝ] ℝ) // IsKahler w})
    (ωY : {w : Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) // IsKahler w})
    (h514 : CompactRealFormVelocity G (metricStabilizer hol ωY.val))

local notation "K₀" => metricStabilizer hol ωY.val

omit [FiniteDimensional ℝ S.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model] [SecondCountableTopology S.carrier] [ConnectedSpace S.carrier]
    [IsManifold 𝓘(ℂ,Y.model) 1 Y.carrier] [T2Space Y.carrier] [SecondCountableTopology Y.carrier]
    [FaithfulSMul G.carrier Y.carrier] in
include deck cover in
theorem equivariantHeatInitialMap
    (hG : IsComplexReductive G.model G.carrier)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace W (G.carrier ⧸ K₀)]
    (hp : ContMDiff 𝓘(ℝ,G.model) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G.carrier → G.carrier ⧸ K₀))
    (hr : CompactRealFormVelocity G K₀) :
    letI : ChartedSpace S.model D :=
      Suspension.liftedChartedSpace (S := S) cover.1.isLocalHomeomorph
    ∃ f : D → G.carrier ⧸ K₀, ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,W) ∞ f ∧
      ∀ (γ : FundamentalGroup S.carrier s₀) d, f (γ • d) = ρ γ • f d := by
  have : PathConnectedSpace S.carrier := cover.2.pathConnectedSpace cover.1.continuous
  have : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hr.1
  obtain ⟨V,a,b,hi,hsplit⟩ := compactForm_of_velocity G K₀ hG hr
  let := a
  let := b
  obtain ⟨d₀,_⟩ := cover.2 s₀
  obtain ⟨e,he⟩ := actionEquivalenceForHeat cover.1 d₀ deck.1.1 deck.1.2
  obtain ⟨f,hf,_,hs⟩ := smoothEquivariantReferenceMap (S := S) cover.1 V hG K₀
    hi hsplit (ρ.comp e.symm.toMonoidHom)
  refine ⟨f,?_,?_⟩
  · have hW := hs W hp
    rw [realModel_agrees S.model] at hW
    exact hW
  · intro γ d
    have hγ := hf (e γ) d
    change f (e γ • d) = ρ (e.symm (e γ)) • f d at hγ
    rw [he,e.symm_apply_apply] at hγ
    exact hγ

include h514 in
/-- A conditional assembly for the positive-time flow step. The solver
receives a smooth equivariant reference map in the chosen quotient atlas. -/
theorem harmonicMetricFromHeat
    [MeasurableSpace S.carrier] [BorelSpace S.carrier]
    (hG : IsComplexReductive G.model G.carrier)
    (red : ReductiveLieSubgroup (cartanExpChart hG).choose
      (groupZariskiClosure (cartanExpChart hG).choose (Set.range ρ)))
    (solve :
      letI : MeasurableSpace S.model := borel S.model
      letI : BorelSpace S.model := ⟨rfl⟩
      letI : ChartedSpace S.model D :=
        Suspension.liftedChartedSpace (S := S) cover.1.isLocalHomeomorph
      letI := LiftedSource.realManifold (S := S) cover.1
      letI : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
      letI : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
      let g := LiftedSource.metric (S := S) π ωS.val
      let k := LiftedSource.metric (S := S) id ωS.val
      ∀ (ν : Measure S.carrier) [IsFiniteMeasure ν], IsRiemannianVolume ν k →
      ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
        [ChartedSpace W (G.carrier ⧸ K₀)]
        [IsManifold 𝓘(ℝ,W) ∞ (G.carrier ⧸ K₀)]
        [SimplyConnectedSpace (G.carrier ⧸ K₀)],
        ContMDiff 𝓘(ℝ,G.model) 𝓘(ℝ,W) ∞ (QuotientGroup.mk : G.carrier → G.carrier ⧸ K₀) →
        SmoothQuotientSections G.model K₀ W →
        ∀ m : (G.carrier ⧸ K₀) → Bil W, IsSmoothRiemannianMetric W m →
          (∀ (b : G.carrier) (q : G.carrier ⧸ K₀) (v w : W),
            m (b • q) (chartDifferential W W (fun p : G.carrier ⧸ K₀ => b • p) q v)
              (chartDifferential W W (fun p : G.carrier ⧸ K₀ => b • p) q w) = m q v w) →
          Hadamard.GeodesicallyComplete m → Hadamard.NPC m →
          ∀ f : D → G.carrier ⧸ K₀, ContMDiff 𝓘(ℝ,S.model) 𝓘(ℝ,W) ∞ f →
            (∀ (γ : FundamentalGroup S.carrier s₀) d, f (γ • d) = ρ γ • f d) →
            ∃ (u : D × ℝ → G.carrier ⧸ K₀) (e q : S.carrier × ℝ → ℝ),
              (∀ r : ℝ, 1 < r → MetricHeatFlow g m (fun z => u (z.1,z.2+r))
                (fun z => e (π z.1,z.2+r)) (fun z => q (π z.1,z.2+r))) ∧
              (∀ (γ : FundamentalGroup S.carrier s₀) x t,
                0 < t → u (γ • x,t) = ρ γ • u (x,t)) ∧
              (∀ z, 0 ≤ e z) ∧ (∀ z, 0 ≤ q z)) :
    let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
    ∃ h : D → G.carrier ⧸ K₀,
      (∀ (γ : FundamentalGroup S.carrier s₀) (d : D), h (γ • d) = ρ γ • h d) ∧
      harmonicOnQuotient S G π ωS.val K₀ h ∧
      ∃ ωXS : {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η},
      IsGHarmonicIntrinsic S G Y hol s₀ ρ π cover deck ωS ωY ωXS ∧
      MetricInFrames ρ C ωY.val ωXS.val ∧
      (∀ (d : D) (g : G.carrier), h d = QuotientGroup.mk g →
        flatForm ρ C ωXS.val d = pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y)) ∧
      ∀ (d : D) (g : G.carrier), principalForm ρ C ωXS.val (pRep ρ d g) = ωY.val ↔
        h d = QuotientGroup.mk g := by
  intro C
  let : MeasurableSpace D := borel D
  have : BorelSpace D := ⟨rfl⟩
  let : MeasurableSpace S.model := borel S.model
  have : BorelSpace S.model := ⟨rfl⟩
  let : ChartedSpace S.model D :=
    Suspension.liftedChartedSpace (S := S) cover.1.isLocalHomeomorph
  let := LiftedSource.realManifold (S := S) cover.1
  have : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  have : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp h514.1
  obtain ⟨V,a,b,hi,hsplit⟩ := compactForm_of_velocity G K₀ hG h514
  let := a
  let := b
  obtain ⟨hsc,n,A,M,hp,hs,m,hm,hiM,hc,hn⟩ := invariantHadamardEuclideanQuotient V hG K₀ hi hsplit
  let W := EuclideanSpace ℝ (Fin n)
  let := A
  let := M
  obtain ⟨ht,hl,hd,hcc,_,_,_,hg,_,hπ,σ,ν,hσ,hν,_,hf,hsσ,hsν,hbd,_⟩ :=
    LiftedSource.liftedMetricAndVolume (S := S) cover.1 ωS.property
  obtain ⟨f,hf₁,hf₂⟩ := equivariantHeatInitialMap S G Y hol s₀ ρ π cover deck ωY hG W hp h514
  obtain ⟨u,e,q,hflow,heq,pe,pq⟩ :=
    solve ν hν W hp hs m hm hiM hc hn f hf₁ hf₂
  obtain ⟨d₀,_⟩ := cover.2 s₀
  obtain ⟨ι,hι⟩ := actionEquivalenceForHeat cover.1 d₀ deck.1.1 deck.1.2
  have hdis : Dissipation ν e q := by
    refine LiftedSource.equivariantHeatDissipation (S := S) cover.1 cover.2 ωS.property hm
      (u := u) pe pq hν hflow ?_
    intro γ
    obtain ⟨δ,rfl⟩ := ι.surjective γ
    refine ⟨fun q => ρ δ • q,?_,hiM (ρ δ),?_⟩
    · exact quotientLeft_smooth G.model K₀ W hp hs (ρ δ)
    · intro x t ht
      rw [hι]
      exact heq δ x t ht
  obtain ⟨_,_,_,_,h,_,hreg,he,hten⟩ :=
    limitOfDissipatingFlow_generalTarget hg hσ V hG K₀ hi hsplit ρ red W hp hs m hm hiM hc hn
      hπ hbd u e q hflow heq hdis
  exact ⟨h,he,equivariantHarmonicDescentIntrinsic S G Y hol s₀ ρ π cover deck ωS ωY h514
    hG W hp hs m hm hiM hc hn h he hreg hten⟩

end ComplexFiberBundle.Analysis.HarmonicMaps
end
