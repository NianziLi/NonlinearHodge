import NonlinearBKNMorphism.Geometry.HarmonicMetrics.IntrinsicReductionReadout
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.HarmonicSimpsonCalculation
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SmoothUnitarySections
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.ReductionAtlasOverlap

noncomputable section

open NonlinearHodge.PaperGeometry TopologicalSpace ChartedSpace Filter
open scoped Manifold ContDiff Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
  (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical InSheets flatForm principalForm
    smoothClosed_iff_coordinates holomorphicAction_iff_coordinates)
open NzLean.NonlinearHarmonicMetrics.Corollary513
  (metricOrbit metricStabilizer MetricInFrames fiberwiseKahlerOrbitEquivalence)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.Corollary513 (FormField inversePullAction)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion (Joint InCoordinates Sheet)
open Set

open ComplexFiberBundle.Analysis.HarmonicMaps
namespace ComplexFiberBundle.Geometry.HarmonicMetrics

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u

variable (S G Y : ComplexManifold.{u})
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [FiniteDimensional ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model]
    [FiniteDimensional ℂ Y.model]
    [IsManifold 𝓘(ℂ,S.model) 1 S.carrier] [T2Space S.carrier]
    [SecondCountableTopology S.carrier] [ConnectedSpace S.carrier]
    [CompactSpace S.carrier]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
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




open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.RealFormDifferentialExtension
open Siu



/-- Proposition 5.19 in flat and unitary charts. For the given harmonic
fiber metric we recover its reduction and smooth unitary frames on every
sheet. The principal operators and the nonlinear Simpson operators are
identified there, their pseudo-curvatures vanish, and all admissible
choices give the same coefficients in each common flat frame. -/
def associatedSimpsonHiggsPair
    (ωXS : let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
        {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η})
    : Prop :=
    let K := metricStabilizer hol ωY.val
    let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
    ∃! f : D → G.carrier ⧸ K,
      harmonicOnQuotient S G π ωS.val K f ∧
      (∀ (γ : FundamentalGroup S.carrier s₀) d, f (γ • d) = ρ γ • f d) ∧
      (∀ (d : D) (g : G.carrier), f d = QuotientGroup.mk g →
        flatForm ρ C ωXS.val d = pullTwo ωY.val (fun y : Y.carrier => g⁻¹ • y)) ∧
      (∀ (d : D) (g : G.carrier), principalForm ρ C ωXS.val (pRep ρ d g) = ωY.val ↔
        f d = QuotientGroup.mk g) ∧
      ∃ (X : Submodule ℝ G.model) (c : ChartedSpace X K),
        let _ := c
        ∃ b : LieGroup 𝓘(ℝ,X) ∞ K,
          let _ := b
          ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,G.model) ∞ K.subtype ∧
          ∃ hsplit : Function.Bijective (fun z : X × X =>
            differential X G.model K.subtype z.1 + Complex.I • differential X G.model K.subtype z.2),
          ∀ p : S.carrier, ∀ x ∈ (chartAt S.model p).target,
          (∃ τ : S.model → D, LiftGerm π p x τ) ∧
          ∀ τ : S.model → D, LiftGerm π p x τ →
            let unitary := fun a : S.model → G.carrier =>
              (∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a z) ∧
              ∀ᶠ z in 𝓝 x, principalForm ρ C ωXS.val (pRep ρ (τ z) (a z)) = ωY.val
            (∃ a, unitary a) ∧
            ∀ a, unitary a →
              simpsonCorrespondenceAt G K X hsplit S Y a x ∧
              (∀ q : S.carrier, (chartAt S.model p).symm x ∈ (chartAt S.model q).source →
               ∀ σ : S.model → D, LiftGerm π q (transition p q x) σ →
               ∀ a₂ : S.model → G.carrier,
                 ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a₂ (transition p q x) →
                 (∀ᶠ z in 𝓝 (transition p q x),
                   principalForm ρ C ωXS.val (pRep ρ (σ z) (a₂ z)) = ωY.val) →
                 ∃ γ : FundamentalGroup S.carrier s₀,
                   (∀ᶠ z in 𝓝 x, τ z = γ • σ (transition p q z)) ∧
                   ∀ v, localAlpha G K X hsplit a x v = localAd G (ρ γ)
                     (localAlpha G K X hsplit a₂ (transition p q x)
                       (fderiv ℝ (transition p q) x v))) ∧
              ∀ (ωS' : {w : S.carrier → (S.model →L[ℝ] S.model →L[ℝ] ℝ) // IsKahler w})
                (ωY' : {w : Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) // IsKahler w})
                (ωXS' : {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
                  (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
                  SmoothVertical S.model ρ π C η}),
                let K' := metricStabilizer hol ωY'.val
                CompactRealFormVelocity G K' →
                IsGHarmonicIntrinsic S G Y hol s₀ ρ π cover deck ωS' ωY' ωXS' →
                ∀ (X' : Submodule ℝ G.model) [ChartedSpace X' K'] [LieGroup 𝓘(ℝ,X') ∞ K'],
                  ContMDiff 𝓘(ℝ,X') 𝓘(ℝ,G.model) ∞ K'.subtype →
                  ∀ hsplit' : Function.Bijective (fun z : X' × X' =>
                    differential X' G.model K'.subtype z.1 +
                      Complex.I • differential X' G.model K'.subtype z.2),
                  ∀ a' : S.model → G.carrier, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,G.model) ∞ a' x →
                  (∀ᶠ z in 𝓝 x, principalForm ρ C ωXS'.val (pRep ρ (τ z) (a' z)) = ωY'.val) →
                    localAlpha G K X hsplit a x = localAlpha G K' X' hsplit' a' x ∧
                    ∀ u, flatB G K X hsplit a x u 0 = flatB G K' X' hsplit' a' x u 0 ∧
                      flatT G K X hsplit a x u 0 = flatT G K' X' hsplit' a' x u 0 ∧
                      actionField G Y (simpsonB G K X hsplit a x u 0) =
                        actionField G Y (simpsonB G K' X' hsplit' a' x u 0) ∧
                      actionField G Y (simpsonT G K X hsplit a x u 0) =
                        actionField G Y (simpsonT G K' X' hsplit' a' x u 0)

theorem nonlinearHiggsCorrespondence
    (hG : IsComplexReductive G.model G.carrier)
    (hK : CompactRealFormVelocity G (metricStabilizer hol ωY.val))
    (ωXS : let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y.carrier
        {η : FlatTotal D ρ Y.carrier → (Y.model →L[ℝ] Y.model →L[ℝ] ℝ) //
        (∀ s : S.carrier, IsKahler (fun y : Y.carrier => η (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C η})
    (hω : IsGHarmonicIntrinsic S G Y hol s₀ ρ π cover deck ωS ωY ωXS) :
    associatedSimpsonHiggsPair S G Y hol s₀ ρ π cover deck ωS ωY ωXS := by
  unfold associatedSimpsonHiggsPair
  intro K C
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let _ : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  let _ : FiniteDimensional ℝ S.model := FiniteDimensional.trans ℝ ℂ S.model
  have hfaith : ∀ g : G.carrier, (∀ y : Y.carrier, g • y = y) → g = 1 := by
    intro g hg
    exact FaithfulSMul.eq_of_smul_eq_smul (α := Y.carrier) (fun y => (hg y).trans (one_smul G.carrier y).symm)
  obtain ⟨f,⟨hf,hfv,hflat,hunit,_⟩,_⟩ :=
    harmonicReductionReadout S G Y hol s₀ ρ π cover deck ωS ωY ωXS hω
  refine ⟨f,⟨hf,hfv,hflat,hunit,?_⟩,?_⟩
  · obtain ⟨X,c,b,hi,hsplit⟩ := compactForm_of_velocity G K hG hK
    refine ⟨X,c,?_⟩
    refine ⟨b,?_⟩
    refine ⟨hi,hsplit,?_⟩
    intro p x hx
    refine ⟨existsLiftGerm cover.1 cover.2 p hx,?_⟩
    intro τ ht unitary
    refine ⟨?_,?_⟩
    · obtain ⟨a,ha,he⟩ := smooth_representative S G cover.1
        (LiftedSource.base_smooth (S := S) ωS.property) (fun _ _ _ => rfl) hf hx ht
      refine ⟨a,ha,?_⟩
      filter_upwards [he] with z hz
      exact (hunit _ _).mpr hz.symm
    intro a ha
    have ea : ∀ᶠ z in 𝓝 x, (QuotientGroup.mk (a z) : G.carrier ⧸ K) = f (τ z) :=
      ha.2.mono fun _ h => ((hunit _ _).mp h).symm
    refine ⟨harmonic_simpsonAt G K X hsplit S Y a x hG hK.1 hi hol hfaith cover.1 cover.2
      deck.1.1 deck.1.2 ρ ωS.property hf hfv hx ht ha.1 ea,?_,?_⟩
    · intro q hq σ hσ a₂ ha₂ he₂
      exact reductionOverlap S G K X hsplit hi hG hK.1 cover.1 deck.1.1 deck.1.2 ρ hfv
        hx hq ht hσ ha.1.self_of_nhds ha₂ ea (he₂.mono fun _ h => ((hunit _ _).mp h).symm)
    intro ωS' ωY' ωXS' K' hK' hω' X' c' b' hi' hsplit' a' ha' he'
    obtain ⟨f',⟨hf',hfv',_,hunit',_⟩,_⟩ :=
      harmonicReductionReadout S G Y hol s₀ ρ π cover deck ωS' ωY' ωXS' hω'
    have eb : ∀ᶠ z in 𝓝 x, (QuotientGroup.mk (a' z) : G.carrier ⧸ K') = f' (τ z) :=
      he'.mono fun _ h => ((hunit' _ _).mp h).symm
    have eq := quotient_alpha_independent S G K X hsplit hi cover.1 cover.2 deck.1.1
      deck.1.2 ρ ωS.property hf hfv hG hK.1 K' hK'.1 X' hsplit' hi'
      ωS'.property hf' hfv' hx ht ha.1.self_of_nhds ha' ea eb
    refine ⟨eq,?_⟩
    intro u
    obtain ⟨eb₁,et₁⟩ := localSimpsonIdentification G K X hsplit a x
    obtain ⟨eb₂,et₂⟩ := localSimpsonIdentification G K' X' hsplit' a' x
    simp only [eb₁,et₁,eb₂,et₂,flatB,flatT,add_zero,eq,and_self]
  · intro f' h'
    funext d
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (f d)
    exact ((h'.2.2.2.1 d g).mp ((hunit d g).mpr hg.symm)).trans hg

end ComplexFiberBundle.Geometry.HarmonicMetrics
