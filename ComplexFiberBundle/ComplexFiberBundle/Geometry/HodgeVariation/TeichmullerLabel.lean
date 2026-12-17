import ComplexFiberBundle.Geometry.HodgeVariation.ChartLabel
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMovingCoordinates

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff Classical
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas SurfaceMarking.MarkedClassification
open DiskParametrix DiskParametrix.ProductComparison
open OrbitDefect DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

variable {n : ℕ} {B : Opens (Coord n)} {S : Type u} [TopologicalSpace S]

open SurfaceMarking.MarkedPatch
variable [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S} {g : ℕ}


open SurfaceMarking.MarkedPoints
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open OrbitDefect.Marked

namespace ChartLabel

variable (A : UnifiedDiskPatch.{u,u} o g) {b c : A.R.base} {a k : DirectDiffeo o}


variable {G E R Z ι ν η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    {H : Charts G Z η} {e : η} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L : Atlas P E S G ι} {J : Atlas Q R S G ν} {v : FixedTensor ι E Z}
    [CompactSpace S] [T2Space S]

/-- A point labelled by a marked isomorphism can occur at only one
parameter of the chosen patch, even when its label uses a different
change of marking. -/
theorem ctw_parameter (hg : HasGenus S g) (h2 : 2 ≤ g)
    (ha : isotopyClass o a = isotopyClass o (MarkedMaps.unitMark o))
    {x : stableClasses J (A.R.familyCharts A.m c) H e F}
    (hl : CTWLabel o (d A b a) L v x) : b = c := by
  obtain ⟨k,hk,hf,hi,_⟩ := hl
  exact parameter A hg h2 ha hk hf hi

end ChartLabel

end ComplexFiberBundle.Geometry.HodgeVariation.SliceNN
end
