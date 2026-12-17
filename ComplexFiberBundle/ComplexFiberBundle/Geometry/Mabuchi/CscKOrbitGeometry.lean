import ComplexFiberBundle.Geometry.Mabuchi.CscKOrbitLocus
import ComplexFiberBundle.Geometry.Mabuchi.OrbitPlotComparison
import ComplexFiberBundle.Geometry.Mabuchi.NormalizedPotentialClass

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

open OrbitMinimum Aubin
variable {J E : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {P : LieChart J E} {W : HolAction P n Y} {r : ℝ}


/-- The energy-zero representatives of all cscK metrics in the fixed class. -/
def normalizedLocus (Ω : Forms n Y) : Set (Y → ℝ) :=
  {u | ∃ η, RepresentsForm Ω η u ∧ AM Ω u = 0 ∧ cscK η}

/-- The isomorphism identifies all normalized cscK potentials, with the
same quotient map as in the ambient connection formula. -/
theorem normalized_range (ho : Kahler Ω)
    (h : LocusIdentification W Ω r) :
    ∃ u : (J ⧸ W.stabilizer Ω) → Y → ℝ,
      Function.Injective u ∧ Set.range u = normalizedLocus Ω ∧
      ∀ q, RepresentsForm Ω (formOrbit W Ω q) (u q) ∧ AM Ω (u q) = 0 := by
  let : TopologicalSpace (PotentialSpace Ω) := PotentialOrbit.potentialPatchTopology Ω
  obtain ⟨_,_,_,e,he,_,_⟩ := h
  refine ⟨fun q => normalized (e q).val,?_,?_,?_⟩
  · intro q q' heq
    exact e.injective (Subtype.ext (normalized_injective Ω heq))
  · ext u
    constructor
    · rintro ⟨q,rfl⟩
      have hn := normalized_spec (e q).val
      exact ⟨(e q).val.val,hn.1,hn.2,(e q).property⟩
    · rintro ⟨η,hη,hu,hc⟩
      let v : PotentialSpace Ω := ⟨η,ho,hη.2.1,u,hη.1,hη.2.2⟩
      let z : ↥(locus Ω) := ⟨v,hc⟩
      refine ⟨e.symm z,?_⟩
      change normalized (e (e.symm z)).val = u
      rw [e.apply_symm_apply]
      exact (normalized_eq_iff v u).mpr ⟨hη,hu⟩
  · intro q
    rw [← he q]
    exact normalized_spec (e q).val

variable [ChartedSpace E J]

/-- The topology is that of smooth metric coefficients on compact
subpatches. Smooth plots in the submanifold are detected by joint
smoothness in the parameter and fiber variables. The induced connection
and the ambient one agree on every such plot. -/
def GeometricIdentification (W : HolAction P n Y) (Ω : Forms n Y) (r : ℝ) : Prop :=
  LocusIdentification W Ω r ∧
  (∃ u : (J ⧸ W.stabilizer Ω) → Y → ℝ,
    Function.Injective u ∧ Set.range u = normalizedLocus Ω ∧
    ∀ q, RepresentsForm Ω (formOrbit W Ω q) (u q) ∧ AM Ω (u q) = 0) ∧
  (∃ R : P.RealForm (W.stabilizer Ω), GeodesicAndHarmonic W Ω R) ∧
  ∃ p : OrbitPresentation W Ω, letI := p.charts
    FiniteDimensional ℝ p.W ∧
    IsManifold 𝓘(ℝ,p.W) ∞ (J ⧸ W.stabilizer Ω) ∧
    CompleteLengthMetric p.g ∧
    ∀ (d : ℕ) (f : Rn d → J ⧸ W.stabilizer Ω) (x : Rn d),
      ContMDiffAt 𝓘(ℝ,Rn d) 𝓘(ℝ,p.W) ∞ f x ↔ ∀ (c : Patch n Y) z, z ∈ c.dom →
        ∀ a b, ContDiffAt ℝ ∞ (fun y : Rn d × Coord n =>
          formOrbit W Ω (f y.1) c y.2 a b) (x,z)

theorem geometry [ConnectedSpace J] [LieGroup 𝓘(ℝ,E) ∞ J] [FiniteDimensional ℝ E]
    (ho : Kahler Ω) (hp : P.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ J)
    {R : P.RealForm (W.stabilizer Ω)} (hg : GeodesicAndHarmonic W Ω R)
    (hc : ∀ q, scalarIs (formOrbit W Ω q) r)
    (ht : ∀ η, PotentialClass Ω η → cscK η → ∃ g, W.orbit Ω g = η)
    (p : OrbitPresentation W Ω) (hmetric : letI := p.charts; CompleteLengthMetric p.g) :
    GeometricIdentification W Ω r := by
  have hi := identify_locus hg hc ht
  let := p.charts
  refine ⟨hi,normalized_range ho hi,⟨R,hg⟩,p,inferInstance,p.manifold,hmetric,?_⟩
  intro d f x
  exact (orbitPlotComparison hp p f x).trans (hg.1 d f x)

end ComplexFiberBundle.Geometry.Mabuchi.FullOrbit
end
