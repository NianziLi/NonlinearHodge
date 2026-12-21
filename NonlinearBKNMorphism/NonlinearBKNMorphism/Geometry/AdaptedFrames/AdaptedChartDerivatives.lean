import NonlinearBKNMorphism.Geometry.AdaptedFrames.AdaptedFrames

/-! # The Jacobians of biholomorphic adapted coordinates

The complex-linear tangent equivalence and its inverse are the derivatives of
the chart and inverse chart. Their inverse laws follow from the chain rule for
an open partial homeomorphism, via mathlib's `MDifferentiable.mfderiv`.
-/

noncomputable section

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open Filter CoverDolbeault
open scoped Manifold Topology

variable {X S E B V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]

/-- Adapted coordinates locally present the given map as the first projection.
The coordinate maps are complex-differentiable in both directions on their
domains. This data suffices to construct every Jacobian in the atlas. -/
def ofBiholomorphicCharts (f : X → S) (U : OpenCover X ι)
    (chart : ι → OpenPartialHomeomorph X (B × V)) (base : ι → OpenPartialHomeomorph S B)
    (source : ∀ i, (chart i).source = U.U i)
    (inBase : ∀ i (x : U.U i), f x.val ∈ (base i).source)
    (adapted : ∀ i (x : U.U i), (chart i x.val).1 = base i (f x.val))
    (hchart : ∀ i, (chart i).MDifferentiable 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V)))
    (hbase : ∀ i, (base i).MDifferentiable 𝓘(ℂ,B) 𝓘(ℂ,B)) :
    Atlas (E := E) (B := B) f U V where
  chart := chart
  base := base
  source := source
  inBase := inBase
  adapted := adapted
  holomorphic x := by
    obtain ⟨i, hi⟩ := U.covers x
    have hx : x ∈ (chart i).source := (source i).symm ▸ hi
    have hb := inBase i ⟨x, hi⟩
    have ht : (chart i x).1 ∈ (base i).target := by
      rw [adapted i ⟨x, hi⟩]
      exact (base i).map_source hb
    have hfst := mdifferentiableAt_fst.comp x ((hchart i).mdifferentiableAt hx)
    have hf := ((hbase i).mdifferentiableAt_symm ht).comp x hfst
    apply hf.congr_of_eventuallyEq
    filter_upwards [(U.U i).isOpen.mem_nhds hi] with y hy
    change f y = (base i).symm (chart i y).1
    rw [adapted i ⟨y, hy⟩, (base i).left_inv (inBase i ⟨y, hy⟩)]
  totalD i x := (hchart i).mfderiv (by rw [source i]; exact x.property)
  baseD i x := (hbase i).mfderiv (inBase i x)
  total_derivative i x := ((hchart i).mdifferentiableAt (by rw [source i]; exact x.property)).hasMFDerivAt
  base_derivative i x := ((hbase i).mdifferentiableAt (inBase i x)).hasMFDerivAt

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
