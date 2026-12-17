import ComplexFiberBundle.Geometry.WeilCriterion.WeilSlopeAtlas

/-! # The change of horizontal graph coordinates uses the transition derivative -/

noncomputable section
open scoped Manifold Topology
namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
open CoverDolbeault

universe u
variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

/-- Chain rule for the actual overlap map from the i-th product chart to
the j-th. Inverse holomorphicity is required only at the indicated point. -/
theorem transition_mfderiv_apply (i j : ι) (x : X) (hi : x ∈ U.U i) (hj : x ∈ U.U j)
    (hinv : MDifferentiableAt (𝓘(ℂ,B).prod 𝓘(ℂ,V)) 𝓘(ℂ,E) (k.chart i).symm (k.chart i x)) (w : B × V) :
    mfderiv (𝓘(ℂ,B).prod 𝓘(ℂ,V)) (𝓘(ℂ,B).prod 𝓘(ℂ,V)) ((k.chart j) ∘ (k.chart i).symm) (k.chart i x) w =
      k.totalD j ⟨x,hj⟩ ((k.totalD i ⟨x,hi⟩).symm w) := by
  have hx : x ∈ (k.chart i).source := (k.source i).symm ▸ hi
  have germ : (k.chart i).symm ∘ (k.chart i) =ᶠ[𝓝 x] id := by
    filter_upwards [(k.chart i).open_source.mem_nhds hx] with y hy
    exact (k.chart i).left_inv hy
  have h := germ.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,E))
  rw [mfderiv_comp x hinv (k.total_derivative i ⟨x,hi⟩).mdifferentiableAt,
    (k.total_derivative i ⟨x,hi⟩).mfderiv, mfderiv_id] at h
  have hw := congrArg (fun T : E →L[ℂ] E => T ((k.totalD i ⟨x,hi⟩).symm w)) h
  change (mfderiv (𝓘(ℂ,B).prod 𝓘(ℂ,V)) 𝓘(ℂ,E) (k.chart i).symm (k.chart i x))
    (k.totalD i ⟨x,hi⟩ ((k.totalD i ⟨x,hi⟩).symm w)) = (k.totalD i ⟨x,hi⟩).symm w at hw
  rw [ContinuousLinearEquiv.apply_symm_apply] at hw
  have houter : MDifferentiableAt 𝓘(ℂ,E) (𝓘(ℂ,B).prod 𝓘(ℂ,V)) (k.chart j) ((k.chart i).symm (k.chart i x)) := by
    rw [(k.chart i).left_inv hx]
    exact (k.total_derivative j ⟨x,hj⟩).mdifferentiableAt
  rw [mfderiv_comp (k.chart i x) houter hinv, (k.chart i).left_inv hx,
    (k.total_derivative j ⟨x,hj⟩).mfderiv]
  exact congrArg (fun e : E => k.totalD j ⟨x,hj⟩ e) hw

/-- The slope overlap formula written directly with the manifold derivative
of the transition between the two product charts. -/
theorem slope_transition_mfderiv (a : k.SlopeAtlas) (i j : ι) (x : X)
    (hi : x ∈ U.U i) (hj : x ∈ U.U j)
    (hinv : MDifferentiableAt (𝓘(ℂ,B).prod 𝓘(ℂ,V)) 𝓘(ℂ,E) (k.chart i).symm (k.chart i x))
    (v : B) :
    a.slope j ⟨x,hj⟩ (k.baseD j ⟨x,hj⟩ ((k.baseD i ⟨x,hi⟩).symm v)) =
      (mfderiv (𝓘(ℂ,B).prod 𝓘(ℂ,V)) (𝓘(ℂ,B).prod 𝓘(ℂ,V))
        ((k.chart j) ∘ (k.chart i).symm) (k.chart i x) (v, a.slope i ⟨x,hi⟩ v)).2 := by
  rw [k.transition_mfderiv_apply i j x hi hj hinv]
  exact a.overlap i j x hi hj v

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
