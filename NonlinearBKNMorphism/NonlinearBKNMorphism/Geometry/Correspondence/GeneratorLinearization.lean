import NonlinearBKNMorphism.Geometry.Correspondence.CompactChart
import NonlinearBKNMorphism.Geometry.Correspondence.ActionLinearization

/-!
# The infinitesimal field in a Bochner chart

In a chart conjugating the compact group to its tangent representation,
the transformed velocity is homogeneous on every line through zero.
Differentiating along this line identifies it with the original linear
part. Thus the zero locus in the new coordinates is exactly the kernel.
-/

noncomputable section
namespace NonlinearBKNMorphism.ProjectiveMonodromy

open NonlinearHodge.PaperGeometry NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set
open scoped Manifold Topology ContDiff

universe u

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem infinitesimal_conjugacy (d : OpenPartialHomeomorph E E)
    (F : E → E) (p : E) (hp : p ∈ d.source) (hz : F p = 0)
    (hf : DifferentiableAt ℂ F p) (h₀ : d p = 0)
    (hid : fderiv ℂ d p = ContinuousLinearMap.id ℂ E) (hd : ContDiffOn ℂ ∞ d d.source)
    (A : ℝ → E →L[ℂ] E)
    (ha : ∀ x ∈ d.source, HasDerivAt (fun t => A t (d x)) (fderiv ℂ d x (F x)) 0)
    (x : E) (hx : x ∈ d.source) : fderiv ℂ d x (F x) = fderiv ℂ F p (d x) := by
  have hT : (0 : E) ∈ d.target := h₀ ▸ d.map_source hp
  have hP : d.symm 0 = p := by rw [← h₀, d.left_inv hp]
  have hD := hd.contDiffAt (d.open_source.mem_nhds hp)
  have hi : HasFDerivAt d.symm (ContinuousLinearMap.id ℂ E) 0 := by
    apply d.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℂ E) hT
    rw [hP]
    have h := (hD.differentiableAt (by simp)).hasFDerivAt
    rw [hid] at h
    exact h
  let c (z : ℂ) := d.symm (z • d x)
  have h₁ : HasDerivAt (fun z : ℂ => z • d x) (d x) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_const (d x)
  have hc : HasDerivAt c (d x) 0 :=
    hi.comp_hasDerivAt_of_eq 0 h₁ (by simp)
  have hc₀ : c 0 = p := by simp [c,hP]
  have he := ((hD.fderiv_right (m := 1) (by simp)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc₀.symm
  have he' := he.clm_apply (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc₀.symm)
  simp only [Function.comp_apply, hc₀, hz, map_zero, zero_add, hid,
    ContinuousLinearMap.id_apply] at he'
  have ht : ∀ᶠ z : ℂ in 𝓝 0, z • d x ∈ d.target :=
    h₁.continuousAt.eventually (d.open_target.eventually_mem (by simpa using hT))
  have hline : HasDerivAt (fun z : ℂ => z • fderiv ℂ d x (F x))
      (fderiv ℂ d x (F x)) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_const (fderiv ℂ d x (F x))
  apply hline.unique
  apply he'.congr_of_eventuallyEq
  filter_upwards [ht] with z hz'
  have aux := ha (c z) (d.map_target hz')
  have e : d (c z) = z • d x := d.right_inv hz'
  simp only [e, map_smul] at aux
  exact ((ha x hx).const_smul z).unique aux

private theorem coordinate_injective (d : OpenPartialHomeomorph E E)
    (hd : ContDiffOn ℂ ∞ d d.source) (hi : ContDiffOn ℂ ∞ d.symm d.target)
    (x : E) (hx : x ∈ d.source) : Function.Injective (fderiv ℂ d x) := by
  have df := (hd.contDiffAt (d.open_source.mem_nhds hx)).differentiableAt (by simp)
  have dg := (hi.contDiffAt (d.open_target.mem_nhds (d.map_source hx))).differentiableAt (by simp)
  have he : d.symm ∘ d =ᶠ[𝓝 x] id := d.eventually_left_inverse hx
  have e := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x dg df, fderiv_id] at e
  exact (show Function.LeftInverse (fderiv ℂ d.symm (d x)) (fderiv ℂ d x)
    from fun z => DFunLike.congr_fun e z).injective

end Model

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) (v : L.G.Lie)

local notation "C" => (L.G.flowClosure v : Type)

private theorem real_velocity (p : L.Y.carrier)
    (d : OpenPartialHomeomorph L.Y.model L.Y.model)
    (hs : d.source ⊆ (chartAt L.Y.model p).target) (hd : ContDiffOn ℂ ∞ d d.source)
    (A : C → L.Y.model →L[ℂ] L.Y.model)
    (he : ∀ x ∈ d.source, ∀ k : C, d (chartAct L p k.val x) = A k (d x))
    (x : L.Y.model) (hx : x ∈ d.source) :
    HasDerivAt (fun t : ℝ => A ⟨_, L.G.realExp_mem_flowClosure v t⟩ (d x))
      (fderiv ℂ d x (field L v p x)) 0 := by
  let e := chartAt L.Y.model p
  have h₀ : e (flow L v 0 (e.symm x)) = x := by rw [flow_zero, e.right_inv (hs hx)]
  have h := flow_chart_deriv L v p (e.symm x) 0 (by rw [flow_zero]; exact e.map_target (hs hx))
  rw [h₀] at h
  have H := (hd.contDiffAt (d.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hu := real_axis_deriv (H.hasFDerivAt.comp_hasDerivAt_of_eq 0 h h₀.symm)
  exact hu.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (he x hx ⟨_, L.G.realExp_mem_flowClosure v t⟩).symm)

/-- In a chart tangent to the identity the vector field is conjugate
to its linear part at the zero. The coordinate change simultaneously
identifies its zero set with the kernel of this linear part. -/
theorem linearized_field (H : Subgroup L.G.Points)
    (hk : L.G.CompactRealForm (H : Set L.G.Points)) (hv : L.G.Tangent (H : Set L.G.Points) v.val)
    (p : L.Y.carrier) (x₀ : L.Y.model) (hx : x₀ ∈ (chartAt L.Y.model p).target)
    (hz : field L v p x₀ = 0) :
    ∃ e : OpenPartialHomeomorph L.Y.model L.Y.model,
      x₀ ∈ e.source ∧ e.source ⊆ (chartAt L.Y.model p).target ∧ e x₀ = 0 ∧
      fderiv ℂ e x₀ = ContinuousLinearMap.id ℂ L.Y.model ∧
      ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target ∧
      (∀ x ∈ e.source, fderiv ℂ e x (field L v p x) = fderiv ℂ (field L v p) x₀ (e x)) ∧
      ∀ x ∈ e.source, field L v p x = 0 ↔
        e x ∈ LinearMap.ker (fderiv ℂ (field L v p) x₀).toLinearMap := by
  let _ : CompactSpace C := L.G.flowClosure_compact H hk v hv
  let _ := FiniteDimensional.completeSpace ℂ L.Y.model
  obtain ⟨U, hU, a, hact, _⟩ := compact_chart_action L p v x₀ hx hz
  obtain ⟨e, he, hu, h₀, hid, hd, hi, hconj, _⟩ := a.linearize
  have hs := hu.trans hU
  have hA (x : L.Y.model) (h : x ∈ e.source) (k : C) :
      e (chartAct L p k.val x) = a.tangent k (e x) := by
    have h' := (hconj x h k).2
    change e (a.act k x) = a.tangent k (e x) at h'
    exact (congrArg e (congrFun (congrFun hact k) x)).symm.trans h'
  have hy := infinitesimal_conjugacy e (field L v p) x₀ he hz
    (field_diff L v p hx) h₀ hid hd
    (fun t => a.tangent ⟨_, L.G.realExp_mem_flowClosure v t⟩)
    (real_velocity L v p e hs hd a.tangent hA)
  refine ⟨e, he, hs, h₀, hid, hd, hi, hy, fun x hx' => ?_⟩
  change field L v p x = 0 ↔ fderiv ℂ (field L v p) x₀ (e x) = 0
  rw [← hy x hx']
  exact (map_eq_zero_iff _ (coordinate_injective e hd hi x hx')).symm

end NonlinearBKNMorphism.ProjectiveMonodromy
