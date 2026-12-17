import ComplexFiberBundle.Geometry.Mabuchi.FullOrbitFromTransitivity
import ComplexFiberBundle.Geometry.Mabuchi.HarmonicMabuchiForms
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit Orbit.LieChart Orbit.FixedMetric IntegralTransport PotentialConnection
open Homogeneous GeodesicTrace InducedOrbit MeasureTheory
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

namespace ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y]
    [ConnectedSpace Y] [T2Space Y] {Ω : Forms n Y}

open ComplexFiberBundle.Algebra.LieAlgebras
open NzLean.NonlinearHarmonicMetrics.Definition515
open Albanese

variable {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
    {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
    {a : AlbaneseMap n Y V T} {ι : Type*} {L : LineAtlas n Y ι} {r : ℝ}

open NonlinearHodge.PaperGeometry.Suspension
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.Corollary513 (metricStabilizer)
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Algebra.LieGroups.FixedClassLift
open CompactRealFormMetricDescent CartanGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open OrbitLimits HarmonicOrbit
open private analyticAtlas from ComplexFiberBundle.Geometry.Mabuchi.OrbitSmoothQuotient

/-- For every marked universal cover of the compact Kähler base, the
global form and its harmonic vertical tensor live on the same suspension. -/
def PolarizedSuspensions (A : PolarizedAction L (complexFrame G)) (ho : Kahler Ω)
    (hL : InChernClass L Ω) (hc : scalarIs Ω r) : Prop :=
  letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  letI : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas
  letI : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  ∀ (S : ComplexManifold.{0}) [ConnectedSpace S.carrier] [CompactSpace S.carrier]
    (s₀ : S.carrier) {D : Type} [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S.carrier s₀) D]
    [ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
    (π : D → S.carrier) (cover : IsCoveringMap π ∧ Function.Surjective π)
    (deck :
      ((∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d) ∧
        (∀ d e : D, π e = π d → ∃! γ : FundamentalGroup S.carrier s₀, γ • d = e)) ∧
      (∃ d₀ : D, π d₀ = s₀ ∧
        ∀ (c : Path s₀ s₀) (d : D),
          (∃ l : Path d₀ d, ∀ t, π (l t) = c t) ↔
            d = (FundamentalGroup.fromPath (X := S.carrier) (x := s₀) ⟦c⟧)⁻¹ • d₀))
    (ωS : {w : S.carrier → Form S.model // IsKahler w})
    (ρ : FundamentalGroup S.carrier s₀ →* (identityManifold G).carrier),
    (let hG := (polarizedHarmonicTarget A ho hL ⟨r,hc⟩).1
     ReductiveLieSubgroup (cartanExpChart hG).choose
       (groupZariskiClosure (cartanExpChart hG).choose (Set.range ρ))) →
    letI := identityAction A
    letI := identityFaithful A
    letI : IsScalarTower ℝ ℂ (identityManifold G).model := inferInstanceAs (IsScalarTower ℝ ℂ G.model)
    ∃ θ : {w : Y → Form (Coord n) // IsKahler w},
      ComplexFiberBundle.Geometry.KahlerFibrations.Coupling.Represents θ.val Ω ∧
      metricStabilizer (identityHolomorphic A) θ.val =
        identityIntersection G (polarizedStabilizer A Ω) ∧
      GlobalMabuchiFamily S s₀ π cover deck ωS (identityManifold G)
        (identityHolomorphic A) (identityJoint A) ρ θ Ω r

def AlbaneseSuspensions [T2Space T] (B : KernelGroup a G) (ho : Kahler Ω)
    (hc : scalarIs Ω r) : Prop :=
  letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  letI : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas
  letI : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  ∀ (S : ComplexManifold.{0}) [ConnectedSpace S.carrier] [CompactSpace S.carrier]
    (s₀ : S.carrier) {D : Type} [TopologicalSpace D] [SimplyConnectedSpace D]
    [MulAction (FundamentalGroup S.carrier s₀) D]
    [ContinuousConstSMul (FundamentalGroup S.carrier s₀) D]
    (π : D → S.carrier) (cover : IsCoveringMap π ∧ Function.Surjective π)
    (deck :
      ((∀ (γ : FundamentalGroup S.carrier s₀) (d : D), π (γ • d) = π d) ∧
        (∀ d e : D, π e = π d → ∃! γ : FundamentalGroup S.carrier s₀, γ • d = e)) ∧
      (∃ d₀ : D, π d₀ = s₀ ∧
        ∀ (c : Path s₀ s₀) (d : D),
          (∃ l : Path d₀ d, ∀ t, π (l t) = c t) ↔
            d = (FundamentalGroup.fromPath (X := S.carrier) (x := s₀) ⟦c⟧)⁻¹ • d₀))
    (ωS : {w : S.carrier → Form S.model // IsKahler w})
    (ρ : FundamentalGroup S.carrier s₀ →* G.carrier),
    (letI := B.connected
     let hG := (albaneseReductivity B ho ⟨r,hc⟩).2.1
     ReductiveLieSubgroup (cartanExpChart hG).choose
       (groupZariskiClosure (cartanExpChart hG).choose (Set.range ρ))) →
    letI := B.connected
    letI := kernelAction B.action
    letI := kernelFaithful B.action
    ∃ θ : {w : Y → Form (Coord n) // IsKahler w},
      ComplexFiberBundle.Geometry.KahlerFibrations.Coupling.Represents θ.val Ω ∧
      metricStabilizer (kernelHolomorphic B.action) θ.val = stabilizer B.action Ω ∧
      GlobalMabuchiFamily S s₀ π cover deck ωS G
        (kernelHolomorphic B.action) (kernelJoint B.action) ρ θ Ω r

theorem polarizedSuspensions (A : PolarizedAction L (complexFrame G)) (ho : Kahler Ω)
    (hL : InChernClass L Ω) (hc : scalarIs Ω r) : PolarizedSuspensions A ho hL hc := by
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  intro S _ _ s₀ D _ _ _ _ π cover deck ωS ρ red
  exact polarizedMabuchiEquation S s₀ π cover deck ωS A ho hL r hc ρ red

theorem albaneseSuspensions [T2Space T] (B : KernelGroup a G) (ho : Kahler Ω)
    (hc : scalarIs Ω r) : AlbaneseSuspensions B ho hc := by
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let : IsManifold 𝓘(ℂ,Coord n) ⊤ Y := analyticAtlas
  let : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact (Coord n) Y
  intro S _ _ s₀ D _ _ _ _ π cover deck ωS ρ red
  exact albaneseMabuchiEquation S s₀ π cover deck ωS B ho r hc ρ red

end ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
end
