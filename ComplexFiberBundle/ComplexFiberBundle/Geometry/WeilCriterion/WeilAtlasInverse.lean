import ComplexFiberBundle.Geometry.WeilCriterion.WeilFlatCriterion
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Holomorphicity of the inverse adapted charts

The atlas already contains the inverse of each chart Jacobian. Passing
to the preferred coordinate on the source gives an ordinary partial
homeomorphism with invertible derivative, so its continuous inverse has
the prescribed inverse Jacobian.
-/

noncomputable section

open Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault

variable {X S E B V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

/-- The inverse adapted chart has derivative the inverse total Jacobian.
No compatibility of other manifold charts is needed at this point. -/
theorem inverseDerivative_of_atlas (i : ι) (x : U.U i) :
    HasMFDerivAt 𝓘(ℂ,B × V) 𝓘(ℂ,E) (k.chart i).symm (k.chart i x.val)
      (k.totalD i x).symm.toContinuousLinearMap := by
  let c := chartAt E x.val
  let d := k.chart i
  have hx : x.val ∈ d.source := (k.source i).symm ▸ x.property
  have hc : x.val ∈ c.source := mem_chart_source E x.val
  have h := k.total_derivative i x
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hd : HasFDerivAt (d ∘ c.symm) (k.totalD i x).toContinuousLinearMap (c x.val) := by
    simpa only [mfld_simps, hasFDerivWithinAt_univ, d, c] using! h.2
  have hinv := d.symm.continuousAt (d.map_source hx)
  have hcomp : ContinuousAt (c ∘ d.symm) (d x.val) := by
    apply ContinuousAt.comp _ hinv
    rw [d.left_inv hx]
    exact c.continuousAt hc
  have hlocal : ∀ᶠ y in 𝓝 (d x.val), (d ∘ c.symm) ((c ∘ d.symm) y) = y := by
    have hm : d.symm (d x.val) ∈ c.source := by rwa [d.left_inv hx]
    filter_upwards [d.open_target.mem_nhds (d.map_source hx), hinv (c.open_source.mem_nhds hm)]
      with y hy hy'
    simp only [Function.comp_apply, c.left_inv hy', d.right_inv hy]
  have hder : HasFDerivAt (d ∘ c.symm) (k.totalD i x).toContinuousLinearMap
      ((c ∘ d.symm) (d x.val)) := by
    rw [Function.comp_apply, d.left_inv hx]
    exact hd
  have h' := HasFDerivAt.of_local_left_inverse hcomp hder hlocal
  refine ⟨hinv, ?_⟩
  simpa only [mfld_simps, hasFDerivWithinAt_univ, d, c, (k.chart i).left_inv hx] using! h'

/-- The inverse holomorphicity input in the Weil criterion follows
from the atlas itself. -/
theorem inverseHol_of_atlas (i : ι) (x : U.U i) :
    MDifferentiableAt 𝓘(ℂ,B × V) 𝓘(ℂ,E) (k.chart i).symm (k.chart i x.val) :=
  (k.inverseDerivative_of_atlas i x).mdifferentiableAt

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
