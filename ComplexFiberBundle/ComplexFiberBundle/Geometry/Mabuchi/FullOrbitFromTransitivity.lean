import ComplexFiberBundle.Geometry.Mabuchi.CscKOrbitGeometry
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

open private realLie from ComplexFiberBundle.Geometry.Mabuchi.ClosedPolarizedAction

/-- Geometric assertions for the identity component of the Albanese kernel. -/
def AlbaneseLocus [T2Space T] (B : KernelGroup a G) (Ω : Forms n Y) (r : ℝ) : Prop :=
  letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  ConnectedSpace G.carrier ∧ IsComplexReductive G.model G.carrier ∧
  IsConnectedCompactForm G (stabilizer B.action Ω) ∧
  CompactRealFormVelocity G (stabilizer B.action Ω) ∧
  ∃ P : LieChart G.carrier G.model,
    P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ G.carrier ∧
    ∃ W : HolAction P n Y, (∀ g, W.back g = B.act g⁻¹) ∧
      W.stabilizer Ω = stabilizer B.action Ω ∧
      Nonempty (MomentMap W Ω) ∧ GeometricIdentification W Ω r

theorem albaneseLocus_of_transitive [T2Space T] (B : KernelGroup a G) (ho : Kahler Ω)
    (hc : scalarIs Ω r)
    (ht : ∀ η, PotentialClass Ω η → cscK η → ∃ g : G.carrier, pull (B.act g) Ω = η) :
    AlbaneseLocus B Ω r := by
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := realLie G
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  let : ConnectedSpace G.carrier := B.connected
  obtain ⟨P,hp,W,hb,hs,_,hc',_,⟨p,hm⟩,_,M,R,hg⟩ := albaneseGeodesicOrbit B ho r hc
  obtain ⟨hf,hr,hk⟩ := albaneseReductivity B ho ⟨r,hc⟩
  refine ⟨B.connected,hr,hf,hk,P,hp,W,hb,hs,M,geometry ho hp hg hc' ?_ p hm⟩
  intro η hη hsc
  obtain ⟨g,he⟩ := ht η hη hsc
  refine ⟨g⁻¹,?_⟩
  change pull (W.back g⁻¹) Ω = η
  rw [hb,inv_inv]
  exact he

/-- The stabilizer inside the identity group is the identity component
of the full polarized stabilizer, even when the whole group is disconnected. -/
def PolarizedLocus (A : PolarizedAction L (complexFrame G)) (Ω : Forms n Y) (r : ℝ) : Prop :=
  letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let H := identityManifold G
  let K := polarizedStabilizer A Ω
  ConnectedSpace H.carrier ∧ IsComplexReductive G.model H.carrier ∧
  IsConnectedCompactForm H (identityIntersection G K) ∧
  CompactRealFormVelocity H (identityIntersection G K) ∧
  (∀ k : K, k ∈ connectedComponent (1 : K) ↔
    (k : G.carrier) ∈ connectedComponent (1 : G.carrier)) ∧
  ∃ P : LieChart H.carrier G.model,
    P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ H.carrier ∧
    ∃ W : HolAction P n Y, (∀ g, W.back g = A.act (Subtype.val g)⁻¹) ∧
      W.stabilizer Ω = identityIntersection G K ∧
      Nonempty (MomentMap W Ω) ∧ GeometricIdentification W Ω r

theorem polarizedLocus_of_transitive (A : PolarizedAction L (complexFrame G)) (ho : Kahler Ω)
    (hL : InChernClass L Ω) (hc : scalarIs Ω r)
    (ht : letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
      ∀ η, PotentialClass Ω η → cscK η →
        ∃ g : (identityManifold G).carrier, pull (A.act (Subtype.val g)) Ω = η) :
    PolarizedLocus A Ω r := by
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let : LieGroup 𝓘(ℝ,G.model) ∞ (identityManifold G).carrier := realLie (identityManifold G)
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  obtain ⟨P,hp,W,hb,hs,hf,hk,hc',_,⟨p,hm⟩,M,R,hg⟩ := polarizedGeodesicOrbit A ho hL r hc
  obtain ⟨hr,hv,_,_⟩ := polarizedHarmonicTarget A ho hL ⟨r,hc⟩
  rw [hs] at hf
  refine ⟨inferInstance,hr,hf,hv,hk,P,hp,W,hb,hs,M,geometry ho hp hg hc' ?_ p hm⟩
  intro η hη hsc
  obtain ⟨g,he⟩ := ht η hη hsc
  refine ⟨g⁻¹,?_⟩
  have hback : W.back g⁻¹ = A.act (Subtype.val g) :=
    (hb g⁻¹).trans (congrArg A.act (inv_inv (Subtype.val g)))
  exact (congrArg (fun b => pull b Ω) hback).trans he

end ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
end
