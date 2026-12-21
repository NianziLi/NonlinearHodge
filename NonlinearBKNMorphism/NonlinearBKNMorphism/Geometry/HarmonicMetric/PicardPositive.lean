import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardAdjusted
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PicardBaseTwist
import NonlinearBKNMorphism.Geometry.HarmonicMetric.BranchedPositive

/-!
# Supplement to Example 3.7. The obstruction to selection on a polarized threefold

One and the same line has a positive metric on the total space and,
for each individual fiber, a smooth metric on the total space whose
restriction is cscK there. A family of cscK forms on nearby fibers
cannot even be continuous in the two test charts at the branch point.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
open Set Filter Topology Manifold
open scoped Manifold ContDiff Classical
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open Coupling.Global Subfibrations Bochner Bochner.Line.Atlas
local notation "J" => 𝓘(ℂ,ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "K" => 𝓘(ℂ,M)
local notation "Z" => Coord 2
local notation "J₂" => 𝓘(ℂ,Coord 2)
local notation "R" => 𝓘(ℝ,M)
local notation "R₂" => 𝓘(ℝ,Coord 2)
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 85000


open HarmonicMetric.CompactPositive
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S]
  [IsManifold 𝓘(ℂ,ℂ) ∞ S] [CompactSpace S] (B : Branch S)

def PositiveLine {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] (L : Line.Atlas E X) : Prop :=
  Subfibrations.Hermitian (complexJ E X) L.c₁ ∧ ClosedTwo L.c₁

/-- Keeping the entire frame system fixed, only the metric is varied. -/
def Individual (A : Line.Atlas ℂ S) (n : ℕ) : Prop :=
  ∀ s, ∃ (v : B.atlas.Projective → ℝ) (hv : ContMDiff R 𝓘(ℝ,ℝ) ∞ v),
    let N := B.baseTwist (scale B.atlas.metricAtlas v hv) A n
    Twisted.inClass (B.twist s) (B.restrictForm N.c₁ s) ∧ B.SplitCurvature N s

def PositivePolarization : Prop :=
  ∃ (u : B.atlas.Projective → ℝ) (hu : ContMDiff R 𝓘(ℝ,ℝ) ∞ u) (A : Line.Atlas ℂ S),
    let L := scale B.atlas.metricAtlas u hu
    B.RelPositive L ∧ PositiveLine A ∧
    ∃ m : ℕ, ∀ n ≥ m, PositiveLine (B.baseTwist L A n) ∧ B.Individual A n

theorem individual (A : Line.Atlas ℂ S) (n : ℕ) : B.Individual A n := by
  intro s
  obtain ⟨v,hv,h⟩ := B.adjust s
  let N := B.baseTwist (scale B.atlas.metricAtlas v hv) A n
  have hsplit : B.SplitCurvature N s := B.twist_split h A n
  exact ⟨v,hv,B.split_inClass hsplit,hsplit⟩

theorem positive_polarization [SecondCountableTopology S]
    (h₀ : ∃ f : S → Twisted 1, ContMDiff J J₂ ∞ f ∧ ∀ x, Function.Injective (D ℂ Z f x)) :
    B.PositivePolarization := by
  obtain ⟨u,hu,hp⟩ := B.positive_metric
  let L := scale B.atlas.metricAtlas u hu
  obtain ⟨A,hA⟩ := B.base_line L hp h₀
  obtain ⟨m,hm⟩ := B.positive_twist hp hA
  exact ⟨u,hu,A,hp,⟨hA,A.closed_c₁⟩,m,fun n hn =>
    ⟨⟨hm n hn,(B.baseTwist L A n).closed_c₁⟩,B.individual A n⟩⟩

/-- The failure concerns smooth selection, even with positivity on both
compact manifolds and with actual Chern representatives on each fiber. -/
theorem counterexample_positive :
    ∃ B : Branch Branched.Curve,
      CompactSpace B.atlas.Projective ∧ ConnectedSpace B.atlas.Projective ∧
      B.PolarizedFamily ∧ B.PositivePolarization ∧
      (¬ ∃ om : ∀ s, Forms 2 (Twisted (B.twist s)),
        (∀ᶠ s in 𝓝 B.o, Twisted.inClass (B.twist s) (om s)) ∧ B.continuousInCharts om) ∧
      ¬ ∃ Ω : Subfibrations.TwoForm M B.atlas.Projective,
        SmoothTwo Ω ∧ ∀ᶠ s in 𝓝 B.o, Twisted.inClass (B.twist s) (B.restrictForm Ω s) := by
  obtain ⟨D,hx,hy,hp,h⟩ := counterexample_no_choice
  exact ⟨D,hx,hy,hp,D.positive_polarization Branched.exists_immersion,h⟩

end NonlinearBKNMorphism.Polarized.Jumping.Ruled.Branch
