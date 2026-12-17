import ComplexFiberBundle.Geometry.HodgeVariation.GlobalMarkedClass

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold ContinuousMap
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing
open DiskParametrix
open ChartedSpace IsManifold
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v

variable {Q : Type v} [TopologicalSpace Q] [ChartedSpace Plane Q]
    {o : SurfaceOrientation Q} {g : ℕ}

/-- A Hausdorff atlas on all classes of smoothly marked curves, with
each actual disk an injective chart onto an open subset. -/
structure TeichAtlas (o : SurfaceOrientation Q) (g : ℕ)
    [TopologicalSpace ↥(smoothClasses.{u,v} o)]
    [ChartedSpace (Coord (3*g-3)) ↥(smoothClasses.{u,v} o)] : Prop where
  cover : ∀ z : ↥(smoothClasses.{u,v} o), ∃ A : UnifiedDiskPatch.{u,v} o g,
    diskClass A A.R.origin = z
  hol : ∀ A : UnifiedDiskPatch.{u,v} o g,
    ContMDiff 𝓘(ℂ,Coord (3*g-3)) 𝓘(ℂ,Coord (3*g-3)) 1 (diskClass A)
  disk : ∀ A : UnifiedDiskPatch.{u,v} o g,
    ∃ e : OpenPartialHomeomorph ↥(smoothClasses.{u,v} o) (Coord (3*g-3)),
      e ∈ atlas (Coord (3*g-3)) ↥(smoothClasses.{u,v} o) ∧
      e.source = range (diskClass A) ∧ e.target = (A.toPatch.D : Set (Coord (3*g-3))) ∧
      ∀ x : A.R.base, e.symm x.val = diskClass A x

section
variable [CompactSpace Q] [T2Space Q]

theorem disk_center (hg : HasGenus Q g) (h2 : 2 ≤ g) (z : ↥(smoothClasses.{u,v} o)) :
    ∃ A : UnifiedDiskPatch.{u,v} o g, diskClass A A.R.origin = z := by
  obtain ⟨C,hC,he⟩ := z.property
  let _ := C.mark.compactSpace
  let _ := C.mark.t2Space
  obtain ⟨A,k,hk,hi,hm⟩ := UnifiedDiskPatch.realize C.atlas C.mark hC
    (periodsThroughMarking C.mark hg) h2
  have hz : RealizesClass C.mark z :=
    ⟨C,he,Homeomorph.refl _,MarkedMaps.hol_refl _,MarkedMaps.hol_refl _,
      MarkedMaps.Respects.refl _ _⟩
  have hr : MarkedMaps.Respects o C.mark (A.R.marking A.m A.R.origin) k :=
    ⟨MarkedMaps.unitMark o,rfl,hm⟩
  exact ⟨A,unique_class C.mark (realizes_disk A k hk hi hr) hz⟩

theorem teich_atlas (hg : HasGenus Q g) (h2 : 2 ≤ g) :
    ∃ (_t : TopologicalSpace ↥(smoothClasses.{u,v} o))
      (_c : ChartedSpace (Coord (3*g-3)) ↥(smoothClasses.{u,v} o)),
      T2Space ↥(smoothClasses.{u,v} o) ∧
      IsManifold 𝓘(ℂ,Coord (3*g-3)) 1 ↥(smoothClasses.{u,v} o) ∧ TeichAtlas.{u,v} o g := by
  let F := UnifiedDiskPatch.toPatch.{u,v} (o := o) (g := g)
  have hc := UnifiedDiskPatch.direct_centers.{u,v} (o := o) hg h2
  have ext := total_extends_from_centers F hg h2 hc
    (UnifiedDiskPatch.central_extensions h2) UnifiedDiskPatch.holomorphic
  obtain ⟨t,c,ht,hm,h⟩ := DirectCenters.intrinsic_hausdorff_atlas F hg h2 hc
    (extends_of_total F ext) UnifiedDiskPatch.moving
  exact ⟨t,c,ht,hm,disk_center hg h2,fun A => (h A (MarkedMaps.unitMark o)).1,
    fun A => (h A (MarkedMaps.unitMark o)).2⟩

end

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
