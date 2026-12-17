import ComplexFiberBundle.Geometry.Mabuchi.BalancedRigidity
import ComplexFiberBundle.Geometry.Mabuchi.PolarizedOrbitMinimum

noncomputable section
open Set Filter Topology MeasureTheory ChartedSpace
open scoped ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
open VolumeComparison Albanese Aubin OrbitMinimum

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω η : Forms n Y} {r : ℝ} {v : Y → ℝ}
    {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
    {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
    {a : AlbaneseMap n Y V T}

omit [ConnectedSpace Y] in
theorem pull_from_balance (ho : Kahler Ω) (hv : RepresentsForm Ω η v)
    (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (Ω c) x = r)
    (hd : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (η c) x = r)
    (hseg : ∀ P Q p q, RepresentsForm Ω P p → RepresentsForm Ω Q q →
      SegmentTest Ω P Q p q r)
    {f : Bihol n Y} {u : Y → ℝ}
    (hu : RepresentsForm Ω (pull f Ω) u) (ht : Agrees (pull f Ω) (kahlerVolume η)) :
    pull f Ω = η := by
  exact balanced_unique ho hv.2.1 hu hv (fun c x hx => hc (move f c) x hx)
    hd ht (fun _ _ _ _ => rfl) hseg

theorem albanese_transitive_of_segments [T2Space T] (B : KernelGroup a G)
    (ho : Kahler Ω) (hv : RepresentsForm Ω η v)
    (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (Ω c) x = r)
    (hd : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (η c) x = r)
    (hseg : ∀ P Q p q, RepresentsForm Ω P p → RepresentsForm Ω Q q →
      SegmentTest Ω P Q p q r) :
    ∃ g : G.carrier, pull (B.act g) Ω = η := by
  obtain ⟨g,u,hu,_,ht⟩ := albaneseClassMinimum B ho ⟨r,hc⟩ hv
  exact ⟨g,pull_from_balance ho hv hc hd hseg hu ht⟩

variable {ι : Type*} {L : LineAtlas n Y ι}

theorem polarized_transitive_of_segments (A : PolarizedAction L (complexFrame G))
    (ho : Kahler Ω) (hL : InChernClass L Ω) (hv : RepresentsForm Ω η v)
    (hc : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (Ω c) x = r)
    (hd : ∀ c : Patch n Y, ∀ x ∈ c.dom, scalar (η c) x = r)
    (hseg : ∀ P Q p q, RepresentsForm Ω P p → RepresentsForm Ω Q q →
      SegmentTest Ω P Q p q r) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    ∃ g : (identityManifold G).carrier, pull (A.act (Subtype.val g)) Ω = η := by
  let : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  obtain ⟨g,u,hu,_,ht⟩ := polarizedClassMinimum A ho hL ⟨r,hc⟩ hv
  exact ⟨g,pull_from_balance ho hv hc hd hseg hu ht⟩

end ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
end
