import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedDolbeaultLaw

/-! # Differential of an adapted coordinate change on overlaps -/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
open CoverDolbeault
universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

theorem total_chart_derivative (i : ι) (x : U.U i) :
    HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,B × V) (k.chart i) x.val (k.totalD i x).toContinuousLinearMap := by
  have h := k.total_derivative i x
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

theorem inverse_chart_derivative (hinv : k.InverseHolomorphic) (i : ι) (x : U.U i) :
    HasMFDerivAt 𝓘(ℂ,B × V) 𝓘(ℂ,E) (k.chart i).symm (k.chart i x.val)
      (k.totalD i x).symm.toContinuousLinearMap := by
  let e := k.chart i
  have hs : x.val ∈ e.source := (k.source i).symm ▸ x.property
  have he : e.symm (e x.val) = x.val := e.left_inv hs
  have hi := (hinv i x).hasMFDerivAt
  have hf : HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,B × V) e (e.symm (e x.val)) (k.totalD i x).toContinuousLinearMap := by
    rw [he]
    exact k.total_chart_derivative i x
  have hcomp := hf.comp (e x.val) hi
  have germ : e ∘ e.symm =ᶠ[𝓝 (e x.val)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hs)] with z hz
    exact e.right_inv hz
  have hId := (hasFDerivAt_id (𝕜 := ℂ) (e x.val)).congr_of_eventuallyEq germ
  have eq := (hId.unique hcomp.hasFDerivAt).symm
  suffices h : (k.totalD i x).symm.toContinuousLinearMap =
      mfderiv 𝓘(ℂ,B × V) 𝓘(ℂ,E) (k.chart i).symm (k.chart i x.val) by
    rw [h]
    exact hi
  apply ContinuousLinearMap.ext
  intro w
  apply (k.totalD i x).injective
  exact ((k.totalD i x).apply_symm_apply w).trans (DFunLike.congr_fun eq w).symm

/-- Complex Fréchet differential of chart j after inverse chart i. -/
theorem transition_derivative (hinv : k.InverseHolomorphic) (i j : ι)
    (x : U.U i) (hx : x.val ∈ U.U j) :
    HasFDerivAt ((k.chart j) ∘ (k.chart i).symm)
      ((k.totalD j ⟨x.val,hx⟩).toContinuousLinearMap.comp (k.totalD i x).symm.toContinuousLinearMap)
      (k.chart i x.val) := by
  have hf : HasMFDerivAt 𝓘(ℂ,E) 𝓘(ℂ,B × V) (k.chart j)
      ((k.chart i).symm (k.chart i x.val)) (k.totalD j ⟨x.val,hx⟩).toContinuousLinearMap := by
    rw [(k.chart i).left_inv ((k.source i).symm ▸ x.property)]
    exact k.total_chart_derivative j ⟨x.val,hx⟩
  exact (hf.comp _ (k.inverse_chart_derivative hinv i x)).hasFDerivAt

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
