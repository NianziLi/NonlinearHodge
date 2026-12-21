import NonlinearBKNMorphism.Geometry.HodgeVariation.AtlasOfSmoothlyMarkedCurves
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {M V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {D : ι → Opens V} {α : ∀ i, D i → M}

/- The inverse chart maps on open domains are open maps. -/
omit [NormedSpace ℂ V] in
theorem open_parameter [TopologicalSpace M] {U : Opens V} {f : U → M}
    (e : OpenPartialHomeomorph M V) (ht : e.target = (U : Set V))
    (he : ∀ x : U, e.symm x.val = f x) : IsOpenMap f := by
  intro s hs
  have him : f '' s = e.symm '' (Subtype.val '' s) := by
    rw [image_image]
    exact congrArg (fun k : U → M => k '' s) (funext fun x => (he x).symm)
  rw [him]
  apply e.isOpen_image_symm_of_subset_target (U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap s hs)
  rw [ht]
  exact fun _ ⟨x,_,h⟩ => h ▸ x.property

/- Closedness of pairwise equality of the parameters separates
points after giving the class set its chart topology. -/
omit [NormedSpace ℂ V] in
theorem separated [TopologicalSpace M] (cov : ∀ m, ∃ i, m ∈ range (α i))
    (op : ∀ i, IsOpenMap (α i))
    (hc : ∀ i j, IsClosed {z : D i × D j | α i z.1 = α j z.2}) :
    T2Space M := by
  rw [t2_iff_isClosed_diagonal,isClosed_iff_frequently]
  rintro ⟨x,y⟩ h
  obtain ⟨i,a,rfl⟩ := cov x
  obtain ⟨j,b,rfl⟩ := cov y
  apply isClosed_iff_frequently.mp (hc i j) (a,b)
  intro h'
  let k := Prod.map (α i) (α j)
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp h'
  apply h
  filter_upwards [((op i).prodMap (op j) U ho).mem_nhds (mem_image_of_mem k hm)]
    with w hw
  obtain ⟨z,hz,rfl⟩ := hw
  exact hu hz

theorem hausdorff_atlas (r : Realized α)
    (cov : ∀ m, ∃ i, m ∈ range (α i))
    (hc : ∀ i j, IsClosed {z : D i × D j | α i z.1 = α j z.2}) :
    ∃ (_t : TopologicalSpace M) (_c : ChartedSpace V M), T2Space M ∧
      IsManifold 𝓘(ℂ,V) 1 M ∧
      ∀ i, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (α i) ∧ ∃ f : OpenPartialHomeomorph M V,
        f ∈ atlas V M ∧ f.source = range (α i) ∧ f.target = (D i : Set V) ∧
        ∀ x : D i, f.symm x.val = α i x := by
  obtain ⟨t,c,hM,hA⟩ := r
  refine ⟨t,c,separated cov ?_ hc,hM,hA⟩
  intro i
  obtain ⟨f,_,_,ht,he⟩ := (hA i).2
  exact open_parameter f ht he

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedSeparation
end
