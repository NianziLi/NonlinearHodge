import ComplexFiberBundle.Geometry.HodgeVariation.MarkedLabelCenter
import ComplexFiberBundle.Geometry.HodgeVariation.UniqueMarkedRealization

noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe v

variable {n : ℕ} {G E P ι η Z F : Type*} [Group G] [TopologicalSpace G]
    {S : Type v} [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L : Atlas P E S G ι} {u : Coord n → FixedTensor ι E Z}
    {H : Charts G Z η} {e : η}

open FamilyParam
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas
open SurfaceMarking.MarkedClassification SurfaceMarking.MarkedPatch SurfaceMarking.RadialMark
open DiskParametrix DiskParametrix.ProductComparison DiskParametrix.DiskMotion.Cover.Embeddings
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open DeRhamCharts.DifferentialModuli.Comparison
open SliceNN
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate

variable [IsTopologicalGroup G] [FiniteDimensional ℝ E] [Nonempty P]
    [ChartedSpace ℂ S] [T2Space S] [CompactSpace S]
    {Q R ν : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] {g : ℕ}

local instance : ChartedSpace SurfaceMarking.Plane S := smoothCharts S

variable {o : SurfaceOrientation S} {A : UnifiedDiskPatch.{v,v} o g}
    {B : A.R.base → Atlas Q R S G ν} {N : ComplexBase A.R.base}
    {V : Opens (Coord n)}
    {w : Coord n → Space F B (A.R.familyCharts A.m) H e}

/- The tensor determines both the parameter and the isotopically trivial change of
marking. Hence the single representative gives every required label. -/
omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] [Nonempty P] in
theorem SingleLabels.labels
    {j : S → Coord n × SurfaceMarking.Plane → SurfaceMarking.Plane →L[ℝ] SurfaceMarking.Plane}
    (hl : SingleLabels L A u w j V) (hg : HasGenus S g) (h2 : 2 ≤ g) :
    Labels L A u w j V := by
  refine fun t ht b β hβ h => ?_
  obtain ⟨α,_,hα,hd,hu⟩ := hl t ht
  let J := fun s => j s (t,chartAt SurfaceMarking.Plane s s)
  have h₁ : ChartLabel.Realizes A b β J :=
    fun i s hs => h i s hs s (mem_chart_source _ _)
  have h₂ : ChartLabel.Realizes A (w t).1 α J := hd
  obtain ⟨hb,hk⟩ := ChartLabel.realization_unique A hg h2 hβ hα h₁ h₂
  rw [hb,hk]
  exact hu

/-- Local holomorphicity at the marked center using a single realization
of each tensor, with the original marking at the central parameter. -/
theorem local_family_of_single (a : ComplexAtlas S) (pr : Principal L (surfaceAtlas a) H)
    (hg : HasGenus S g) (h2 : 2 ≤ g) (hG : ComplexSemisimple H e)
    (hc : RelativeCoordinates N (A.R.familyCharts A.m))
    (s : TensorMap L (V : Set (Coord n)) u) (h0 : (0 : Coord n) ∈ V)
    (J : BlockStructure V S)
    (hl : SingleLabels L A u w J.J V)
    (hp : N.plots (openParam (V : Set (Coord n)) V.isOpen) (fun t => (w t.val).1)) :
    ∃ U : Set (Coord n), ∃ ho : IsOpen U, 0 ∈ U ∧ U ⊆ (V : Set (Coord n)) ∧
      families F B (A.R.familyCharts A.m) H e N (openParam U ho)
        (fun t => w t.val) := by
  exact local_family a pr hg h2 hG hc s h0 J (hl.center h0) (hl.labels hg h2) hp

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
