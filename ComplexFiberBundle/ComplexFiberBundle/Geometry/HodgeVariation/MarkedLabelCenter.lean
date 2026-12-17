import ComplexFiberBundle.Geometry.HodgeVariation.ExponentialMarkedFamily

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

/-- A single marked realization at the prescribed parameter suffices at
each point. At the central parameter we use the original marking. -/
def SingleLabels (L : Atlas P E S G ι) (A : UnifiedDiskPatch.{v,v} o g)
    {B : A.R.base → Atlas Q R S G ν}
    (u : Coord n → FixedTensor ι E Z) (w : Coord n → Space F B (A.R.familyCharts A.m) H e)
    (j : S → Coord n × SurfaceMarking.Plane → SurfaceMarking.Plane →L[ℝ] SurfaceMarking.Plane)
    (V : Opens (Coord n)) : Prop :=
  ∀ t ∈ (V : Set (Coord n)), ∃ α : DirectDiffeo o,
    (t = 0 → α = MarkedMaps.unitMark o) ∧
    isotopyClass o α = isotopyClass o (MarkedMaps.unitMark o) ∧
    let d := ChartLabel.d A (w t).1 α
    (∀ i s, s ∈ (d i).source → ∀ v,
      let D := fderiv ℝ (d i ∘ (chartAt SurfaceMarking.Plane s).symm)
        (chartAt SurfaceMarking.Plane s s)
      D (j s (t,chartAt SurfaceMarking.Plane s s) v) = Complex.I • D v) ∧
    stablePair L d H e F (u t) ∧ CTWLabel o d L (u t) (w t).2.val

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] [Nonempty P] [T2Space S] [CompactSpace S] in
theorem SingleLabels.center
    {j : S → Coord n × SurfaceMarking.Plane → SurfaceMarking.Plane →L[ℝ] SurfaceMarking.Plane}
    (hl : SingleLabels L A u w j V) (h0 : (0 : Coord n) ∈ V) :
    RealizesVertical (fun x => j x (0,chartAt SurfaceMarking.Plane x x))
      (A.R.marking A.m (w 0).1) := by
  obtain ⟨α,hα,_,hd,_⟩ := hl 0 h0
  have ha := hα rfl
  subst α
  intro s v
  let m := A.R.marking A.m (w 0).1
  let i := A.P.cover.pick (m s).val.2
  have hi : s ∈ (ChartLabel.d A (w 0).1 (MarkedMaps.unitMark o) i).source :=
    ⟨mem_univ _,mem_univ _,A.P.cover.pick_mem (m s).val.2⟩
  exact hd i s hi v

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
