import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyInFrames
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff Classical
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
set_option maxHeartbeats 2400000

variable {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {K : Set ℂ} [CompactSpace K] {W : Set (Coord n)}
/-- On a compact patch, continuous variation of the differential gives
the uniform estimate needed for complex differentiation in sup norm. -/
theorem sup_differentiable {u : Coord n → C(K,Z)}
    (D : K × Coord n → Coord n →L[ℂ] Z)
    (ho : IsOpen W)
    (hd : ∀ z : K, ∀ y ∈ W, HasFDerivAt (fun t => u t z) (D (z,y)) y)
    (hc : ∀ z : K, ∀ y ∈ W, ContinuousAt D (z,y))
    (x : Coord n) (hx : x ∈ W) :
    DifferentiableAt ℂ u x := by
  have hdx : Continuous (fun z : K => D (z,x)) := continuous_iff_continuousAt.mpr
    fun z => (hc z x hx).comp (f := fun z : K => (z,x)) (continuousAt_id.prodMk continuousAt_const)
  let L : Coord n →ₗ[ℂ] C(K,Z) :=
    { toFun := fun v => ⟨fun z => D (z,x) v,hdx.clm_apply continuous_const⟩
      map_add' := fun v w => ContinuousMap.ext fun z => map_add (D (z,x)) v w
      map_smul' := fun c v => ContinuousMap.ext fun z => map_smul (D (z,x)) c v }
  refine ⟨L.toContinuousLinearMap,hasFDerivAt_iff_isLittleO.mpr ?_⟩
  apply Asymptotics.IsLittleO.of_bound
  intro ε he
  let s := {p : K × Coord n | ‖D p - D (p.1,x)‖ < ε}
  have hs : (univ : Set K) ×ˢ {x} ⊆ interior s := by
    rintro ⟨z,y⟩ ⟨_,hy⟩
    change y = x at hy
    subst y
    apply mem_interior_iff_mem_nhds.mpr
    have h : ContinuousAt (fun p : K × Coord n => ‖D p - D (p.1,x)‖) (z,x) :=
      ((hc z x hx).sub (hdx.continuousAt.comp continuousAt_fst)).norm
    exact h.eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨U,V,_,oV,hU,hV,hUV⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton isOpen_interior hs
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    ((ho.inter oV).mem_nhds ⟨hx,hV (mem_singleton x)⟩)
  filter_upwards [ball_mem_nhds x hr] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg _))).mpr
  intro z
  let f := fun t => u t z - D (z,x) t
  have hg (t : Coord n) (ht : t ∈ ball x r) :
      HasFDerivWithinAt f (D (z,t) - D (z,x)) (ball x r) t :=
    ((hd z t (hr' ht).1).sub (D (z,x)).hasFDerivAt).hasFDerivWithinAt
  have hb (t : Coord n) (ht : t ∈ ball x r) : ‖D (z,t) - D (z,x)‖ ≤ ε :=
    (show ‖D (z,t) - D (z,x)‖ < ε from
      interior_subset (hUV ⟨hU (mem_univ z),(hr' ht).2⟩)).le
  have h := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg hb (mem_ball_self hr) hy
  change ‖u y z - u x z - D (z,x) (y - x)‖ ≤ _
  rw [map_sub,sub_sub_sub_comm]
  exact h

variable [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]

theorem sup_patch (g : ℂ × Coord n → Z) (ho : IsOpen W)
    (hg : ∀ z : K, ∀ t ∈ W, ∀ᶠ p in 𝓝 (z.val,t), DifferentiableAt ℂ g p) :
    ∃ u : Coord n → C(K,Z), ∀ t ∈ W,
      DifferentiableAt ℂ u t ∧ ∀ z : K, u t z = g (z.val,t) := by
  have cg (t : Coord n) (ht : t ∈ W) : Continuous (fun z : K => g (z.val,t)) := by
    rw [continuous_iff_continuousAt]
    exact fun z => (hg z t ht).self_of_nhds.continuousAt.comp
      (f := fun y : K => (y.val,t))
      (continuous_subtype_val.continuousAt.prodMk continuousAt_const)
  let u : Coord n → C(K,Z) :=
    fun t => if ht : t ∈ W then ⟨_,cg t ht⟩ else 0
  have hu (t : Coord n) (ht : t ∈ W) (z : K) : u t z = g (z.val,t) := by
    unfold u
    rw [dite_eq_left ht]
    rfl
  let J := ContinuousLinearMap.inr ℂ ℂ (Coord n)
  let D := fun p : K × Coord n => (fderiv ℂ g (p.1.val,p.2)).comp J
  refine ⟨u,fun t ht => ⟨sup_differentiable D ho ?_ ?_ t ht,hu t ht⟩⟩
  · intro z y hy
    have h : HasFDerivAt (fun t => (z.val,t)) J y :=
      (hasFDerivAt_const z.val y).prodMk (hasFDerivAt_id y)
    exact (((hg z y hy).self_of_nhds.hasFDerivAt).comp (f := fun t => (z.val,t)) y h).congr_of_eventuallyEq
      ((ho.eventually_mem hy).mono fun p hp => hu p hp z)
  · intro z y hy
    have h : DifferentiableAt ℂ (fderiv ℂ g) (z.val,y) := differentiableAt_jacobian (hg z y hy)
    have h' : ContinuousAt (fun p : K × Coord n => (p.1.val,p.2)) (z,y) :=
      (continuous_subtype_val.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    exact (h.continuousAt.comp (f := fun p : K × Coord n => (p.1.val,p.2)) h').clm_comp
      continuousAt_const

end ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
