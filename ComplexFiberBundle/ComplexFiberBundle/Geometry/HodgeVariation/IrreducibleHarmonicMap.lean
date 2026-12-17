import ComplexFiberBundle.Geometry.HodgeVariation.MovingHeatLimit
import ComplexFiberBundle.Analysis.HarmonicMaps.IntrinsicHeatAssembly
import ComplexFiberBundle.Analysis.HarmonicMaps.CoverHeat
import ComplexFiberBundle.Geometry.HodgeVariation.FlatGermMonodromy

noncomputable section
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Algebra.LieGroups.Ray
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension TopologicalSpace ChartedSpace Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.Algebra.RealFormDifferentialExtension (differential)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

open MeasureTheory ComplexFiberBundle.Algebra.LieGroups
namespace ComplexFiberBundle.Analysis.HarmonicMaps

open CompactRealFormMetricDescent CartanGeometry HeatFlow HeatFlow.Parabolic

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 6

universe u


open private realModel_agrees from ComplexFiberBundle.Analysis.HarmonicMaps.IntrinsicHeatAssembly

variable (S G : ComplexManifold.{u})
    [InnerProductSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [FiniteDimensional ℂ S.model] [FiniteDimensional ℝ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier] [T2Space S.carrier]
    [CompactSpace S.carrier]
    [Group G.carrier] [IsTopologicalGroup G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier]
    [ConnectedSpace G.carrier]
    (s₀ : S.carrier) (ρ : FundamentalGroup S.carrier s₀ →* G.carrier)
    {D : Type u} [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S.carrier s₀) D]
    [ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
    (π : D → S.carrier) (cover : IsCoveringMap π ∧ Function.Surjective π)
    (deck :
      (∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d) ∧
       (∀ a b : D, π b = π a → ∃! γ : FundamentalGroup S.carrier s₀, γ • a = b))

    (ωS : {w : S.carrier → Bil S.model // IsKahler w})
    (K : Subgroup G.carrier)
    (hG : IsComplexReductive G.model G.carrier)
    (hK : CompactRealFormVelocity G K)
    (ss : SemisimpleGroup G.carrier)
    (L : LieCharts G.carrier) (hl : CompatibleExponential (cartanExpChart hG).choose L)

include hK ss hl deck cover in
/-- Donaldson–Corlette for an irreducible monodromy representation in
the same parabolic convention as the relative de Rham moduli space.
This only uses the group and compact real form, without an auxiliary
action on a polarized variety or a reductivity assumption on the image. -/
theorem irreducibleHarmonicMap (hir : GermContinuation.irreducible L ρ) :
    ∃ h : D → G.carrier ⧸ K,
      (∀ (γ : FundamentalGroup S.carrier s₀) (d : D), h (γ • d) = ρ γ • h d) ∧
      harmonicOnQuotient S G π ωS.val K h := by
  let : MeasurableSpace S.carrier := borel S.carrier
  have : BorelSpace S.carrier := ⟨rfl⟩
  let : MeasurableSpace D := borel D
  have : BorelSpace D := ⟨rfl⟩
  let : MeasurableSpace S.model := borel S.model
  have : BorelSpace S.model := ⟨rfl⟩
  let : ChartedSpace S.model D :=
    Suspension.liftedChartedSpace (S := S) cover.1.isLocalHomeomorph
  let := LiftedSource.realManifold (S := S) cover.1
  have : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  have : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  obtain ⟨V,a,b,hi,hsplit⟩ := compactForm_of_velocity G K hG hK
  let := a
  let := b
  obtain ⟨hsc,n,A,M,hp,hs,m,hm,hiM,hc,hn⟩ := invariantHadamardEuclideanQuotient V hG K hi hsplit
  let W := EuclideanSpace ℝ (Fin n)
  let := A
  let := M
  obtain ⟨ht,hloc,hd,hcc,_,_,_,hg,_,hπ,σ,ν,hσ,hν,_,hf,hsσ,hsν,hbd,_⟩ :=
    LiftedSource.liftedMetricAndVolume (S := S) cover.1 ωS.property

  have : PathConnectedSpace S.carrier := cover.2.pathConnectedSpace cover.1.continuous
  obtain ⟨d₀,_⟩ := cover.2 s₀
  obtain ⟨ι,hι⟩ := actionEquivalenceForHeat cover.1 d₀ deck.1 deck.2
  obtain ⟨f,hf,_,hfs⟩ := smoothEquivariantReferenceMap (S := S) cover.1 V hG K
    hi hsplit (ρ.comp ι.symm.toMonoidHom)
  have hf₁ := hfs W hp
  rw [realModel_agrees S.model] at hf₁
  have hf₂ (γ : FundamentalGroup S.carrier s₀) (d : D) : f (γ • d) = ρ γ • f d := by
    have hγ := hf (ι γ) d
    change f (ι γ • d) = ρ (ι.symm (ι γ)) • f d at hγ
    rw [hι,ι.symm_apply_apply] at hγ
    exact hγ
  have : IsClosed (K : Set G.carrier) := hK.1.isClosed
  have hsm := quotientLeft_smooth G.model K W hp hs
  obtain ⟨u,e,q,hflow,heq,pe,pq,_⟩ := coveringHeatEvolution
    (B := S) cover.1 cover.2 deck.1 deck.2 ωS.property ρ hm hc hn hsm hiM f hf₁ hf₂
  have hdis : Dissipation ν e q := by
    refine LiftedSource.equivariantHeatDissipation (S := S) cover.1 cover.2 ωS.property hm
      (u := u) pe pq hν hflow ?_
    intro γ
    obtain ⟨δ,rfl⟩ := ι.surjective γ
    refine ⟨fun q => ρ δ • q,?_,hiM (ρ δ),?_⟩
    · exact quotientLeft_smooth G.model K W hp hs (ρ δ)
    · intro x t ht
      rw [hι]
      exact heq δ x t ht

  have hiρ (χ : ℂ → G.carrier) (hχ : Cocharacter L χ)
      (proper : ∃ g, ¬ InParabolic χ g) : ¬ ∀ γ, InParabolic χ (ρ γ) := by
    simpa only [inv_one,one_mul,mul_one] using hir χ hχ proper 1
  obtain ⟨_,_,h,_,hreg,he,hten⟩ :=
    irreducibleFlowLimit hg hσ V hG K hi hsplit ρ ss L hl hiρ W hp hs m hm hiM hc hn
      hπ hbd u e q hflow heq hdis
  have hgeom := quotientHeatGeometryIntrinsic G hG K hK W hp hs m hm hiM hc hn
  exact ⟨h,he,harmonicOnLiftedMetric S G π cover.1 ωS K W m hm hgeom h hreg hten⟩


include hK ss hl deck cover in
/-- In a horizontal frame this is the monodromy of the actual flat
connection, not an independently chosen representation. -/
theorem harmonicMapOfFlatConnection (a : Connection L S.carrier) :
    ∃ h : D → G.carrier ⧸ K,
      (∀ (γ : FundamentalGroup S.carrier s₀) (d : D),
        h (γ • d) = GermContinuation.representation a s₀ γ • h d) ∧
      harmonicOnQuotient S G π ωS.val K h := by
  let : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace S.model _
  let : PathConnectedSpace S.carrier := cover.2.pathConnectedSpace cover.1.continuous
  exact irreducibleHarmonicMap S G s₀ (GermContinuation.representation a s₀) π cover
    deck ωS K hG hK ss L hl (GermContinuation.irreducible_rep a s₀)

end ComplexFiberBundle.Analysis.HarmonicMaps
end
