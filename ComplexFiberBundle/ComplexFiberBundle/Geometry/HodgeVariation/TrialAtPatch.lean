import ComplexFiberBundle.Geometry.HodgeVariation.ComposeTrial

noncomputable section
open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff Classical
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
open SurfaceMarking SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas
open SurfaceMarking.MarkedClassification SurfaceMarking.MarkedSeparation
open SurfaceMarking.MarkedPoints SurfaceMarking.MarkedPatch

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace SurfaceMarking.Plane S] {o : SurfaceOrientation S}
  [CompactSpace S] [T2Space S] {g : ℕ}
  {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup K] [NormedSpace ℂ K]
  [FiniteDimensional ℂ W] [FiniteDimensional ℂ K]
  {B : Opens W}
  {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ChartedSpace K Y]
  {p : Y → B} [∀ z, ChartedSpace ℂ (Fiber p z)] {t : B}
  {m : ∀ z, S ≃ₜ Fiber p z}

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- The chosen target parameter may be any point of its patch. Compare
both families to a common centered deformation, and invert the comparison
of the two equal-dimensional patches. -/
theorem trial_at_patch (hg : HasGenus S g) (h2 : 2 ≤ g)
    (A : Patch.{u,v} (Parameter g) o) [ChartedSpace (Parameter g × ℂ) A.X] [T2Space A.X]
    (hn : RegularMark (Parameter g) (Parameter g × ℂ) o A.m)
    (hq : Continuous A.p) {b : A.D} (ha : RegularTrial (Parameter g) (Parameter g × ℂ) A.p b)
    (hp : Continuous p) (hm : RegularMark W K o m) (hz : RegularTrial W K p t)
    (f : Fiber p t ≃ₜ Fiber A.p b) (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    Nonempty (TotalExtension W (Parameter g) K (Parameter g × ℂ) o m A.m f) := by
  let _ := (A.m b).compactSpace
  let _ := (A.m b).t2Space
  obtain ⟨C,d,hd,hd'⟩ := UnifiedDiskPatch.direct_centers hg h2 _
    (A.analytic b) (A.m b) (A.direct b)
  obtain ⟨H,_⟩ := UnifiedDiskPatch.from_trial h2 C hp hm hz (f.trans d)
    (MarkedMaps.hol_trans hf hd) (MarkedMaps.hol_trans hd' hi)
  obtain ⟨J,hJ⟩ := UnifiedDiskPatch.from_trial h2 C hq hn ha d hd hd'
  obtain ⟨R⟩ := inverse_between_patches hg h2 J hJ C.holomorphic
  have h : ∀ᶠ x in 𝓝 t, ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,Parameter g) 1 H.E.base x :=
    Filter.eventually_of_mem (H.E.U.isOpen.mem_nhds H.E.mem) H.E.analytic
  have ht := compose_trial H R ((eventually_eventually_nhds.mpr h).mono
    fun _ h => trial_real_smooth h)
  have he : (f.trans d).trans d.symm = f := by
    ext x
    exact congrArg Subtype.val (d.symm_apply_apply (f x))
  rwa [he] at ht

theorem UnifiedDiskPatch.trial_at (hg : HasGenus S g) (h2 : 2 ≤ g)
    (A : UnifiedDiskPatch.{u,v} o g) {b : A.R.base}
    (hp : Continuous p) (hm : RegularMark W K o m) (hz : RegularTrial W K p t)
    (f : Fiber p t ≃ₜ Fiber A.R.projection b)
    (hf : HolomorphicMap f) (hi : HolomorphicMap f.symm) :
    Nonempty (TotalExtension W (Parameter g) K (Parameter g × ℂ) o m A.toPatch.m f) :=
  trial_at_patch hg h2 A.toPatch A.regular A.holomorphic.continuous
    (A.regular_charts b) hp hm hz f hf hi

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.ProductComparison
end
