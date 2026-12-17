import ComplexFiberBundle.Geometry.Mabuchi.PolarizedGlobalHarmonicForm
import ComplexFiberBundle.Geometry.Mabuchi.QuotientMabuchiEquation

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Suspension
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction IsKahler)
open NzLean.NonlinearHarmonicMetrics.Lemma511 (FlatTotal xRep pRep PrincipalTotal evaluateP)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (pullTwo)
open NzLean.NonlinearHarmonicMetrics.FlatFrameSmoothnessCriterion
  (fiberCoordinates SmoothVertical flatForm principalForm)
open NzLean.NonlinearHarmonicMetrics.Corollary513 (metricStabilizer MetricInFrames)
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
open CompactRealFormMetricDescent CartanGeometry HeatFlow HeatFlow.Parabolic
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Corollary427
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

open ComplexFiberBundle.Geometry.Mabuchi
open Orbit Orbit.LieChart GeodesicTrace InducedOrbit IntegralTransport PotentialConnection
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open NzLean.NonlinearHarmonicMetrics.Corollary513 (fiberwiseKahlerOrbitEquivalence)
open private realLie from ComplexFiberBundle.Geometry.Mabuchi.ClosedPolarizedAction

namespace ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ⊤ Y]
  [T2Space Y] [SecondCountableTopology Y]
  {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [IsTopologicalGroup G.carrier]
  [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  {ι : Type*} {L : LineAtlas n Y ι}

local notation "V" => Coord n
local notation "F" => fiberManifold n Y

variable [CompactSpace Y] [ConnectedSpace Y]
  (S : ComplexManifold.{0}) [ConnectedSpace S.carrier] [CompactSpace S.carrier]
  (s₀ : S.carrier) {D : Type} [TopologicalSpace D] [SimplyConnectedSpace D]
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
  (ωS : {w : S.carrier → Form S.model // IsKahler w})

local notation "Γ" => FundamentalGroup (ComplexManifold.carrier S) s₀
local notation "H₀" => identityManifold G

def GlobalMabuchiFamily (H : ComplexManifold.{0}) [Group H.carrier]
    [IsTopologicalGroup H.carrier] [LieGroup 𝓘(ℂ,H.model) ⊤ H.carrier] [ConnectedSpace H.carrier]
    [MulAction H.carrier Y] [FaithfulSMul H.carrier Y]
    (hol : HolomorphicAction H.model V H.carrier Y)
    (joint : MDifferentiable ((𝓘(ℂ,H.model)).prod (𝓘(ℂ,V))) 𝓘(ℂ,V)
      (fun z : H.carrier × Y => z.1 • z.2))
    (ρ : Γ →* H.carrier) (θ : {w : Y → Form V // IsKahler w}) (Ω : Forms n Y) (r : ℝ) : Prop :=
    letI : TopologicalSpace Γ := ⊥
    letI : DiscreteTopology Γ := ⟨rfl⟩
    let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y
    let B := harmonicDeck S s₀ π cover deck
    ∃ η : {w : FlatTotal D ρ Y → Form V //
      (∀ s : S.carrier, IsKahler (fun y : Y => w (C.symm (s,y)))) ∧
      SmoothVertical S.model ρ π C w},
    IsGHarmonicIntrinsic S H F hol s₀ ρ π cover deck ωS θ η ∧
    MetricInFrames ρ C θ.val η.val ∧
    (∀ d : D, ScalarInCharts n (flatForm ρ C η.val d) (fun _ => r)) ∧
    GlobalCscKForm S H ρ π deck.1.1 cover B joint (flatForm ρ C η.val) r
    ∧ ∃ φ : D → Forms n Y,
      (∀ d, Represents (flatForm ρ C η.val d) (φ d) ∧ PotentialClass Ω (φ d)) ∧
      MabuchiInSheets S π ωS.val φ

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] in
/-- Read out the harmonic map and the actual inverse pullback formula
from the metric predicate on the suspension. -/
theorem readout {H : ComplexManifold.{0}} [Group H.carrier]
    [IsTopologicalGroup H.carrier] [LieGroup 𝓘(ℂ,H.model) ⊤ H.carrier] [ConnectedSpace H.carrier]
    [MulAction H.carrier Y] [FaithfulSMul H.carrier Y]
    (hol : HolomorphicAction H.model V H.carrier Y)
    (ρ : Γ →* H.carrier) (θ : {w : Y → Form V // IsKahler w})
    (η :
      let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y
      {w : FlatTotal D ρ Y → Form V //
        (∀ s : S.carrier, IsKahler (fun y : Y => w (C.symm (s,y)))) ∧
        SmoothVertical S.model ρ π C w})
    (hh : IsGHarmonicIntrinsic S H F hol s₀ ρ π cover deck ωS θ η) :
    let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y
    let K := metricStabilizer hol θ.val
    ∃ h : D → H.carrier ⧸ K, harmonicOnQuotient S H π ωS.val K h ∧
      ∀ (d : D) (g : H.carrier), h d = QuotientGroup.mk g →
        flatForm ρ C η.val d = pullTwo θ.val (fun y : Y => g⁻¹ • y) := by
  intro C K
  let corr := fiberwiseKahlerOrbitEquivalence S H F hol s₀ ρ π cover deck.1 θ
  let q := Classical.choose corr.1
  let e := Classical.choose (ExistsUnique.exists corr.2.2.2.2)
  have he := Classical.choose_spec (ExistsUnique.exists corr.2.2.2.2)
  change (∃ h, (e.symm h).val = η.val ∧
    harmonicOnQuotient S H π ωS.val K (fun d : D => q.symm (h.val d))) at hh
  obtain ⟨h,hm,ht⟩ := hh
  refine ⟨_,ht,?_⟩
  intro d g hg
  rw [← hm,he.2.1 h d]
  have eq : h.val d = q (QuotientGroup.mk g) :=
    (q.apply_symm_apply _).symm.trans (congrArg q hg)
  exact (congrArg Subtype.val eq).trans (Classical.choose_spec corr.1 g)

theorem global_of_geodesic {H : ComplexManifold.{0}} [Group H.carrier]
    [IsTopologicalGroup H.carrier] [LieGroup 𝓘(ℂ,H.model) ⊤ H.carrier] [ConnectedSpace H.carrier]
    [MulAction H.carrier Y] [FaithfulSMul H.carrier Y]
    (hol : HolomorphicAction H.model V H.carrier Y)
    (joint : MDifferentiable ((𝓘(ℂ,H.model)).prod (𝓘(ℂ,V))) 𝓘(ℂ,V)
      (fun z : H.carrier × Y => z.1 • z.2))
    (ρ : Γ →* H.carrier) (θ : {w : Y → Form V // IsKahler w}) (r : ℝ)
    (ho : Kahler om) (hθ : Represents θ.val om)
    (hG : IsComplexReductive H.model H.carrier)
    (hk : CompactRealFormVelocity H (metricStabilizer hol θ.val))
    (P : LieChart H.carrier H.model)
    (hr : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,H.model) ∞ H.carrier)
    (hc : ContMDiffAt 𝓘(ℂ,H.model) 𝓘(ℂ,H.model) ∞ P.e.symm 0)
    (W : HolAction P n Y)
    (hb : ∀ (g : H.carrier) (y : Y), (W.back g).e y = g⁻¹ • y)
    (hs : metricStabilizer hol θ.val = W.stabilizer om)
    (R : P.RealForm (W.stabilizer om))
    (hgeo : GeodesicAndHarmonic W om R)
    (hf : GlobalHarmonicFamily S s₀ π cover deck ωS H hol joint ρ θ r) :
    GlobalMabuchiFamily S s₀ π cover deck ωS H hol joint ρ θ om r := by
  let _ : TopologicalSpace Γ := ⊥
  let _ : DiscreteTopology Γ := ⟨rfl⟩
  let C := fiberCoordinates ρ π cover.2 deck.1.1 deck.1.2 Y
  obtain ⟨η,hη,hM,hcsc,hglob⟩ := hf
  refine ⟨η,hη,hM,hcsc,hglob,?_⟩
  have ht := readout S s₀ π cover deck ωS hol ρ θ η hη
  dsimp only at ht
  rw [hs] at ht hk
  obtain ⟨h,hh,hf⟩ := ht
  refine ⟨formOrbit W om ∘ h,?_,quotient_to_mabuchi hG hk ho hr hc hgeo hh⟩
  intro d
  obtain ⟨_,_,_,_,_,I,_⟩ := hgeo
  refine ⟨?_,I.inClass (h d)⟩
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (h d)
  have hF : flatForm ρ C η.val d = pullTwo θ.val (W.back g).e := by
    rw [hf d g hg.symm,funext (hb g)]
  rw [hF,Function.comp_apply,← hg]
  change Represents _ (formOrbit W om (project _ g))
  rw [formOrbit_project]
  exact represents_pullTwo hθ (W.back g)

end ComplexFiberBundle.Geometry.Mabuchi.HarmonicOrbit
end
