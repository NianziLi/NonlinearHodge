import ComplexFiberBundle.Geometry.HodgeVariation.TeichDiskAtlas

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

/-- The classifier is unique among maps into the entire space of
marked classes, even if their representatives are in other disks. -/
theorem global_classification (A : UnifiedDiskPatch.{u,v} o g) (h2 : 2 ≤ g)
    {U : Type*} [TopologicalSpace U] {M : ComplexBase U}
    {Y : U → Type*} [∀ t, TopologicalSpace (Y t)] [∀ t, ChartedSpace ℂ (Y t)]
    (m : ∀ t, Q ≃ₜ Y t) {φ : U → A.R.base}
    (hφ : ComplexBase.Hol M (manifoldBase A.R.base (3*g-3)) φ)
    (hk : ∀ t, ∃ k : Y t ≃ₜ Fiber A.R.projection (φ t),
      HolomorphicMap k ∧ HolomorphicMap k.symm ∧
      MarkedMaps.Respects o (m t) (A.R.marking A.m (φ t)) k) :
    ∃ (_tb : TopologicalSpace ↥(smoothClasses.{u,v} o))
      (_cb : ChartedSpace (Coord (3*g-3)) ↥(smoothClasses.{u,v} o))
      (_ht : T2Space ↥(smoothClasses.{u,v} o))
      (_hm : IsManifold 𝓘(ℂ,Coord (3*g-3)) 1 ↥(smoothClasses.{u,v} o)),
      TeichAtlas.{u,v} o g ∧
      ComplexBase.Hol M (manifoldBase _ (3*g-3)) (diskClass A ∘ φ) ∧
      (∀ t, RealizesClass (m t) (diskClass A (φ t))) ∧
      ∀ ψ : U → ↥(smoothClasses.{u,v} o),
        (∀ t, RealizesClass (m t) (ψ t)) → ψ = diskClass A ∘ φ := by
  let _ := A.m.symm.compactSpace
  let _ := A.m.symm.t2Space
  have hg := periodsThroughMarking A.m.symm A.hg
  obtain ⟨t,c,ht,hm,h⟩ := teich_atlas.{u,v} (o := o) hg h2
  have hr (x : U) : RealizesClass (m x) (diskClass A (φ x)) := by
    obtain ⟨k,hk,hi,hc⟩ := hk x
    exact realizes_disk A k hk hi hc
  exact ⟨t,c,ht,hm,h,compose_hol (hol_manifold_base (h.hol A)) hφ,hr,
    fun ψ hψ => funext fun x => unique_class (m x) (hψ x) (hr x)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
