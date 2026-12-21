import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedAtlasCore
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
open MarkedGluing MarkedPoints MarkedPatch

universe u v

variable {V M ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {D : ι → Opens V} (b : ∀ i, D i) (α : ∀ i, D i → M)
  (inj : ∀ i, Function.Injective (α i))
  (cov : ∀ m, ∃ i, m ∈ range (α i)) (h : Compatible b α)

/-- The ordinary manifold structure on the set of classes, with each
parameter function equal to the actual inverse of the indicated chart. -/
def Realized (α : ∀ i, D i → M) : Prop :=
  ∃ (_t : TopologicalSpace M) (_c : ChartedSpace V M), IsManifold 𝓘(ℂ,V) 1 M ∧
    ∀ i, ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (α i) ∧ ∃ f : OpenPartialHomeomorph M V,
      f ∈ atlas V M ∧ f.source = range (α i) ∧ f.target = (D i : Set V) ∧
      ∀ x : D i, f.symm x.val = α i x

include inj cov h in
theorem realize : Realized α := by
  let C := core b α inj cov h
  let _ := C.toTopologicalSpace
  let _ := C.toChartedSpace
  have manifold : IsManifold 𝓘(ℂ,V) 1 M := by
    apply isManifold_of_contDiffOn
    intro f g hf hg
    change f ∈ ⋃ (e : PartialEquiv M V) (he : e ∈ C.atlas), {C.openPartialHomeomorph e he} at hf
    change g ∈ ⋃ (e : PartialEquiv M V) (he : e ∈ C.atlas), {C.openPartialHomeomorph e he} at hg
    simp only [mem_iUnion,mem_singleton_iff] at hf hg
    obtain ⟨_,h₁,rfl⟩ := hf
    obtain ⟨_,h₂,rfl⟩ := hg
    obtain ⟨i,rfl⟩ := h₁
    obtain ⟨j,rfl⟩ := h₂
    exact (change_regular b α inj h i j).2.mono (fun _ hz => hz.1)
  refine ⟨C.toTopologicalSpace,C.toChartedSpace,manifold,?_⟩
  intro i
  have hi : localChart b α inj i ∈ C.atlas := mem_range_self _
  let f := C.openPartialHomeomorph (localChart b α inj i) hi
  have hf : f ∈ atlas V M := by
    change f ∈ ⋃ (e : PartialEquiv M V) (he : e ∈ C.atlas), {C.openPartialHomeomorph e he}
    simp only [mem_iUnion,mem_singleton_iff]
    exact ⟨_,hi,rfl⟩
  refine ⟨?_,f,hf,rfl,rfl,chart_inv b α inj i⟩
  have hs : ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ,V) 1 f.symm f.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf)
  have he : α i = (fun x : D i => f.symm x.val) :=
    funext fun x => (chart_inv b α inj i x).symm
  rw [he]
  intro x
  exact contMDiffAt_subtype_iff.mpr ((hs _ x.property).contMDiffAt
    (f.open_target.mem_nhds x.property))

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedAtlas
end
