import ComplexFiberBundle.Geometry.Mabuchi.MabuchiOrbitMinimum
import Batteries.Tactic.OpenPrivate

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

namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open Orbit Orbit.LieChart InducedOrbit IntegralTransport PotentialConnection
open VolumeComparison Albanese Aubin
open private realLie from ComplexFiberBundle.Geometry.Mabuchi.ClosedPolarizedAction

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω η : Forms n Y} {μ : Measure Y}
    {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
    {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
    {a : AlbaneseMap n Y V T}

variable {ι : Type*} {L : LineAtlas n Y ι}

/-- Only the identity component is used. The ambient group of all
polarized automorphisms need not be connected. -/
theorem polarizedMinimum (A : PolarizedAction L (complexFrame G))
    (ho : Kahler Ω) (hL : InChernClass L Ω)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom,
      ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (Ω p) x = r)
    [IsFiniteMeasure μ] {d : Y → ℝ}
    (hd : RelativeDensity (volumeOf Ω) μ d) (mass : μ.real univ = (volumeOf Ω).real univ) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    ∃ (g : (identityManifold G).carrier) (u : Y → ℝ),
      RepresentsForm Ω (pull (A.act (Subtype.val g)) Ω) u ∧
      (∀ (k : (identityManifold G).carrier) w,
        RepresentsForm Ω (pull (A.act (Subtype.val k)) Ω) w → functional Ω μ u ≤ functional Ω μ w) ∧
      Agrees (pull (A.act (Subtype.val g)) Ω) μ := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let _ : LieGroup 𝓘(ℝ,G.model) ∞ (identityManifold G).carrier := realLie (identityManifold G)
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  obtain ⟨P,hp,hp',W,hb,_,hf⟩ := holomorphicPolarizedChart A ho hL hc
  obtain ⟨D⟩ := exponential_nonempty P
  have hlift (g) : ∃ B, HolLift L (W.back g) B := by rw [hb]; exact A.lift _
  obtain ⟨M⟩ := polarizedOrbitMoments A ho hL W hlift D
  have hr := realizesPolarizedIdentity A ho hL hp W hb
  obtain ⟨g,u,hu,hm,he⟩ := cartanMinimum_of_energy (G:=identityManifold G) P hp hp' W ho hf M hr
    hd mass (energyRules ho)
  have eq (k : (identityManifold G).carrier) :
      W.orbit Ω k = pull (A.act (Subtype.val k⁻¹)) Ω :=
    congrArg (fun b => pull b Ω) (hb k)
  refine ⟨g⁻¹,u,Eq.mp (congrArg (fun ρ => RepresentsForm Ω ρ u) (eq g)) hu,?_,
    Eq.mp (congrArg (fun ρ => Agrees ρ μ) (eq g)) he⟩
  intro k w hw
  apply hm
  refine ⟨k⁻¹,?_⟩
  have ek := (eq k⁻¹).trans (congrArg
    (fun j : (identityManifold G).carrier => pull (A.act (Subtype.val j)) Ω) (inv_inv k))
  exact Eq.mpr (congrArg (fun ρ => RepresentsForm Ω ρ w) ek) hw

theorem polarizedClassMinimum (A : PolarizedAction L (complexFrame G))
    (ho : Kahler Ω) (hL : InChernClass L Ω)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom,
      ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (Ω p) x = r)
    {v : Y → ℝ} (hv : RepresentsForm Ω η v) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    ∃ (g : (identityManifold G).carrier) (u : Y → ℝ),
      RepresentsForm Ω (pull (A.act (Subtype.val g)) Ω) u ∧
      (∀ (k : (identityManifold G).carrier) w,
        RepresentsForm Ω (pull (A.act (Subtype.val k)) Ω) w → functional Ω (kahlerVolume η) u ≤ functional Ω (kahlerVolume η) w) ∧
      Agrees (pull (A.act (Subtype.val g)) Ω) (kahlerVolume η) := by
  obtain ⟨hfin,⟨d,hd⟩,hm⟩ := test_measure ho hv
  exact polarizedMinimum A ho hL hc hd hm

end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end
