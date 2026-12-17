import ComplexFiberBundle.Geometry.Mabuchi.CartanOrbitMinimum
import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi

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

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω η : Forms n Y} {μ : Measure Y}
    {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
    {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace T]
    {a : AlbaneseMap n Y V T}

omit [ConnectedSpace Y] in
theorem energyRules (ho : Kahler Ω) : EnergyRules Ω := by
  constructor
  · exact fun _ _ hu r => AM_add_const ho hu.1 hu.2.1 hu.2.2 r
  · exact fun ρ u hu hp hr hv =>
      AM_constant ho hu (fun t => (hp t).2.1) hr (fun t => (hp t).2.2) hv

omit [ConnectedSpace Y] in
theorem test_measure (ho : Kahler Ω) {v : Y → ℝ} (hv : RepresentsForm Ω η v) :
    IsFiniteMeasure (kahlerVolume η) ∧
    (∃ d : Y → ℝ, RelativeDensity (volumeOf Ω) (kahlerVolume η) d) ∧
    (kahlerVolume η).real univ = (volumeOf Ω).real univ := by
  rw [← dV_eq_kahlerVolume hv.2.1,← volumeOf_eq_dV hv.2.1]
  obtain ⟨d,_,_,hd⟩ := volume_density ho hv.2.1
  exact ⟨Orbit.volume_finite hv.2.1,⟨d,hd⟩,Aubin.volume_eq ho hv.1 hv.2.1 hv.2.2⟩

/-- The test measure is fixed on a single orbit. No geodesic from the
base metric to any metric outside the orbit is required. -/
theorem albaneseMinimum [T2Space T] (B : KernelGroup a G)
    (ho : Kahler Ω)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom,
      ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (Ω p) x = r)
    [IsFiniteMeasure μ] {d : Y → ℝ}
    (hd : RelativeDensity (volumeOf Ω) μ d) (mass : μ.real univ = (volumeOf Ω).real univ) :
    ∃ (g : G.carrier) (u : Y → ℝ),
      RepresentsForm Ω (pull (B.act g) Ω) u ∧
      (∀ k w, RepresentsForm Ω (pull (B.act k) Ω) w → functional Ω μ u ≤ functional Ω μ w) ∧
      Agrees (pull (B.act g) Ω) μ :=
  albaneseMinimum_of_energy B ho hc hd mass (energyRules ho)

/-- The volume of an arbitrary metric in the potential class may be used
as the common test measure. -/
theorem albaneseClassMinimum [T2Space T] (B : KernelGroup a G)
    (ho : Kahler Ω)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom,
      ComplexFiberBundle.Geometry.KahlerFibrations.CscK.scalar (Ω p) x = r)
    {v : Y → ℝ} (hv : RepresentsForm Ω η v) :
    ∃ (g : G.carrier) (u : Y → ℝ),
      RepresentsForm Ω (pull (B.act g) Ω) u ∧
      (∀ k w, RepresentsForm Ω (pull (B.act k) Ω) w → functional Ω (kahlerVolume η) u ≤ functional Ω (kahlerVolume η) w) ∧
      Agrees (pull (B.act g) Ω) (kahlerVolume η) := by
  obtain ⟨hfin,⟨d,hd⟩,hm⟩ := test_measure ho hv
  exact albaneseMinimum B ho hc hd hm

end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end
