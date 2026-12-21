import NonlinearBKNMorphism.Analysis.HarmonicMaps.IntrinsicHeatAssembly
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CoverHeat
import NonlinearBKNMorphism.Analysis.HarmonicMaps.RemodelHarmonicSource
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
    [Group G.carrier] [IsTopologicalGroup G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [T2Space G.carrier] [SecondCountableTopology G.carrier]
    [ConnectedSpace G.carrier]
    [IsManifold 𝓘(ℂ,Y.model) 1 Y.carrier] [T2Space Y.carrier]
    [SecondCountableTopology Y.carrier]
    [MulAction G.carrier Y.carrier] [FaithfulSMul G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (s₀ : S.carrier) (ρ : FundamentalGroup S.carrier s₀ →* G.carrier)
    {D : Type u} [TopologicalSpace D] [SimplyConnectedSpace D]
    [act : MulAction (FundamentalGroup S.carrier s₀) D]
    [cts : ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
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


open NzLean.NonlinearHarmonicMetrics.Definition515.SourceRemodel

include h514 in
/-- Donaldson–Corlette and the resulting harmonic family of Kähler forms. -/
theorem donaldsonCorlette
    (hG : IsComplexReductive G.model G.carrier)
    (red : ReductiveLieSubgroup (cartanExpChart hG).choose
      (groupZariskiClosure (cartanExpChart hG).choose (Set.range ρ))) :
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
  let := realInner S
  let : CompactSpace (base S).carrier := inferInstanceAs (CompactSpace S.carrier)
  let : ConnectedSpace (base S).carrier := inferInstanceAs (ConnectedSpace S.carrier)
  let : T2Space (base S).carrier := inferInstanceAs (T2Space S.carrier)
  let : SecondCountableTopology (base S).carrier := inferInstanceAs (SecondCountableTopology S.carrier)
  let : MeasurableSpace (base S).carrier := borel (base S).carrier
  let : BorelSpace (base S).carrier := ⟨rfl⟩
  let : MulAction (FundamentalGroup (base S).carrier s₀) D := act
  let : ContinuousConstSMul (FundamentalGroup (base S).carrier s₀) D := cts
  let : FiniteDimensional ℝ (base S).model := FiniteDimensional.trans ℝ ℂ (base S).model
  let ws : {w : (base S).carrier → Bil (base S).model // IsKahler w} :=
    ⟨form S ωS.val,kahler S ωS.property⟩
  have hA := harmonicMetricFromHeat (base S) G Y hol s₀ ρ π cover deck
    ws ωY h514 hG red
  obtain ⟨h,he,hh,_⟩ := hA (by
    intro _ _ ν _ hν W _ _ _ _ _ _ hp hs m hm hiM hc hn f hf₁ hf₂
    have : IsClosed (K₀ : Set G.carrier) := h514.1.isClosed
    have hsm := quotientLeft_smooth G.model K₀ W hp hs
    obtain ⟨u,e,q,heq,hequiv,pe,pq,_⟩ := coveringHeatEvolution
      (B := base S) cover.1 cover.2 deck.1.1 deck.1.2 ws.property ρ hm hc hn hsm hiM f hf₁ hf₂
    exact ⟨u,e,q,heq,hequiv,pe,pq⟩)
  have hh' := SourceRemodel.harmonic S G π ωS.val K₀ h hh
  exact ⟨h,he,hh',harmonicOrbitDescentIntrinsic S G Y hol s₀ ρ π cover deck ωS ωY h he hh'⟩

end ComplexFiberBundle.Analysis.HarmonicMaps
end
