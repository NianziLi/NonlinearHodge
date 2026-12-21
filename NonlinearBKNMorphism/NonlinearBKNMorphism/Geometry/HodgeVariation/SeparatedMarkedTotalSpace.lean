import NonlinearBKNMorphism.Geometry.HodgeVariation.UniversalMarkedComparison
import NonlinearBKNMorphism.Geometry.HodgeVariation.HausdorffSmoothMarkedClasses
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

theorem LocalModel.open {L X M : Type*} [NormedAddCommGroup L] [NormedSpace ℂ L]
    [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace L X] [ChartedSpace L M]
    {k : X → M} (hk : LocalModel L k) : IsOpenMap k := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨g,hg,he⟩ := hk.2 x
  have h : U ∈ 𝓝 (g (k x)) := hg.symm ▸ hU.mem_nhds hx
  filter_upwards [he,he.self_of_nhds.1.continuousAt h] with y hy hy'
  exact ⟨g y,hy',hy.2⟩

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {V L ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup L] [NormedSpace ℂ L]
  (F : ι → Patch.{u,v} V o) [∀ i, ChartedSpace L (F i).X]

variable [∀ i, T2Space (F i).X] [CompactSpace S] [T2Space S] {g : ℕ}
  [TopologicalSpace ↥(smoothClasses.{u,v} o)] [T2Space ↥(smoothClasses.{u,v} o)]
  [TopologicalSpace (TotalSpace.{u,v} o)] [ChartedSpace L (TotalSpace.{u,v} o)]

omit [NormedSpace ℂ V] in
theorem total_separated (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hc : Centers F) (hb : Continuous (base.{u,v} o))
    (hF : ∀ i a, LocalModel L (chartPoint (F i) a)) : T2Space (TotalSpace.{u,v} o) := by
  constructor
  intro w z hwz
  by_cases h : base o w = base o z
  · obtain ⟨i,a,he⟩ := centers_cover F hc (base o w)
    obtain ⟨x,_,hx⟩ := range_chartPoint (F i) a w _ he
    obtain ⟨y,_,hy⟩ := range_chartPoint (F i) a z _ (he.trans h)
    have hxy : x ≠ y := fun hxy => hwz (hx.symm.trans ((congrArg _ hxy).trans hy))
    obtain ⟨U,V,hU,hV,hx',hy',hd⟩ := t2_separation hxy
    let c := chartPoint (F i) a
    exact ⟨c '' U,c '' V,(hF i a).open _ hU,(hF i a).open _ hV,
      ⟨x,hx',hx⟩,⟨y,hy',hy⟩,Set.disjoint_image_of_injective (chartPoint_injective hg h2 _ _) hd⟩
  · obtain ⟨U,V,hU,hV,hw,hz,hd⟩ := t2_separation h
    exact ⟨_,_,hU.preimage hb,hV.preimage hb,hw,hz,hd.preimage (base o)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
