import ComplexFiberBundle.Geometry.Mabuchi.OrbitCriticalPoint
import ComplexFiberBundle.Geometry.Mabuchi.OrbitCartan
import ComplexFiberBundle.Geometry.Mabuchi.AlbaneseClosedAction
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

theorem cartanMinimum_of_energy [IsTopologicalGroup G.carrier] [ConnectedSpace G.carrier]
    (P : LieChart G.carrier G.model)
    (hp : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,G.model) ∞ G.carrier)
    (hp' : ContMDiffAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ P.e.symm 0)
    (W : HolAction P n Y) (ho : Kahler Ω)
    (hf : IsConnectedCompactForm G (W.stabilizer Ω))
    (M : MomentMap W Ω) (hr : RealizesHamiltonians W Ω)
    [IsFiniteMeasure μ] {d : Y → ℝ}
    (hd : RelativeDensity (volumeOf Ω) μ d) (mass : μ.real univ = (volumeOf Ω).real univ)
    (rules : EnergyRules Ω) :
    ∃ (g : G.carrier) (u : Y → ℝ), RepresentsForm Ω (W.orbit Ω g) u ∧
      (∀ w, OnOrbit W Ω w → functional Ω μ u ≤ functional Ω μ w) ∧
      Agrees (W.orbit Ω g) μ := by
  let _ : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := realLie G
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  obtain ⟨D⟩ := exponential_nonempty P
  obtain ⟨hD,sur⟩ := orbitCartan G _ hf P hp hp' D
  have R : P.RealForm (W.stabilizer Ω) :=
    orbitRealForm G _ hf.2.1.1 hf.2.2.1 P hp hp'
  exact minimize_of_energy ho R M D rules hD sur hr hd mass

theorem albaneseMinimum_of_energy [T2Space T] (B : KernelGroup a G)
    (ho : Kahler Ω)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom,
      ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (Ω p) x = r)
    [IsFiniteMeasure μ] {d : Y → ℝ}
    (hd : RelativeDensity (volumeOf Ω) μ d) (mass : μ.real univ = (volumeOf Ω).real univ)
    (rules : EnergyRules Ω) :
    ∃ (g : G.carrier) (u : Y → ℝ),
      RepresentsForm Ω (pull (B.act g) Ω) u ∧
      (∀ k w, RepresentsForm Ω (pull (B.act k) Ω) w → functional Ω μ u ≤ functional Ω μ w) ∧
      Agrees (pull (B.act g) Ω) μ := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let _ : LieGroup 𝓘(ℝ,G.model) ∞ G.carrier := realLie G
  let _ : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  let _ : ConnectedSpace G.carrier := B.connected
  obtain ⟨P,hp,hp',W,hb,hs⟩ := closedAction B.action Ω
  have hf : IsConnectedCompactForm G (W.stabilizer Ω) := by
    rw [hs]
    exact (albaneseReductivity B ho hc).1
  obtain ⟨D⟩ := exponential_nonempty P
  have hlift (g) : ∃ b, B.action.act b = W.back g := ⟨g⁻¹,(hb g).symm⟩
  have hk : PresentsKernel a B.action := B.image
  obtain ⟨M⟩ := albaneseOrbitMoments B.action ho hk W hlift D
  have hr := realizesAlbanese B.action hk ho hp W hb
  obtain ⟨g,u,hu,hm,he⟩ := cartanMinimum_of_energy (G:=G) P hp hp' W ho hf M hr hd mass rules
  have eq (k : G.carrier) : W.orbit Ω k = pull (B.act k⁻¹) Ω :=
    congrArg (fun b => pull b Ω) (hb k)
  rw [eq] at hu he
  refine ⟨g⁻¹,u,hu,?_,he⟩
  intro k w hw
  apply hm
  refine ⟨k⁻¹,?_⟩
  rw [eq,inv_inv]
  exact hw

end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end
