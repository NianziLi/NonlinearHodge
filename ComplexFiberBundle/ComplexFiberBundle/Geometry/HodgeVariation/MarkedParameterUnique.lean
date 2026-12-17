import ComplexFiberBundle.Geometry.HodgeVariation.UnifiedDiskPatch

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold ContinuousMap
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure
open DiskParametrix.ProductComparison MarkedPoints MarkedGluing

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v


private theorem patch_parameter_unique {Q : Type v} [TopologicalSpace Q] [ChartedSpace Plane Q]
    {o : SurfaceOrientation Q} {g : ℕ} (hg : 2 ≤ g) [T2Space Q] [CompactSpace Q] (hgen : HasGenus Q g)
    {V : Type*} [NormedAddCommGroup V] (D : Patch.{u,v} V o)
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {m : Q ≃ₜ Y}
    {x y : D.D}
    (a : Y ≃ₜ Fiber D.p x) (b : Y ≃ₜ Fiber D.p y)
    (ha : HolomorphicMap a) (ha' : HolomorphicMap a.symm)
    (hma : MarkedMaps.Respects o m (D.m x) a)
    (hb : HolomorphicMap b) (hb' : HolomorphicMap b.symm)
    (hmb : MarkedMaps.Respects o m (D.m y) b) : x = y := by
  apply parameter_injective D hgen hg (MarkedMaps.unitMark o)
  apply Subtype.ext
  exact class_eq.mpr ⟨⟨a.symm.trans b,MarkedMaps.hol_trans ha' hb,MarkedMaps.hol_trans hb' ha,
    hma.symm.trans hmb⟩⟩

/-- In the same marked disk, two parameters realizing a marked curve
through marked biholomorphisms must be equal. -/
theorem marked_parameter_unique {Q : Type v} [TopologicalSpace Q] [ChartedSpace Plane Q]
    {o : SurfaceOrientation Q} {g : ℕ} (hg : 2 ≤ g) (D : UnifiedDiskPatch.{u,v} o g)
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {m : Q ≃ₜ Y}
    {x y : D.R.base}
    (a : Y ≃ₜ Fiber D.R.projection x) (b : Y ≃ₜ Fiber D.R.projection y)
    (ha : HolomorphicMap a) (ha' : HolomorphicMap a.symm)
    (hma : MarkedMaps.Respects o m (D.R.marking D.m x) a)
    (hb : HolomorphicMap b) (hb' : HolomorphicMap b.symm)
    (hmb : MarkedMaps.Respects o m (D.R.marking D.m y) b) : x = y := by
  let _ : T2Space Q := D.m.symm.t2Space
  let _ : CompactSpace Q := D.m.symm.compactSpace
  exact patch_parameter_unique hg (periodsThroughMarking D.m.symm D.hg) D.toPatch
    (m := m) (x := x) (y := y) a b ha ha' hma hb hb' hmb

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
