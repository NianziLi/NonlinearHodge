import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedGaussManin

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}
    {H : D ≃ Part L A U} {T : HolProduct L A s}
    {C C' : GeometricChart plots} {a : C.D.Pts} {a' : C'.D.Pts}
    {B B' : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {b' : B'.D.Pts}
    {r r' : S}
    (k : ProductGerm H T C a B b r) (k' : ProductGerm H T C' a' B' b' r')

include k k' in
theorem same_center (hc : C.c a = C'.c a') : B.c b = B'.c b' := by
  have h : (⟨(H (C.c a)).val,k.mem⟩ : Part L A T.U) =
      ⟨(H (C'.c a')).val,k'.mem⟩ :=
    Subtype.ext (congrArg (fun x => (H x).val) hc)
  have he := k.center
  rw [h,k'.center] at he
  exact congrArg Subtype.val he.symm

/-- Both readings factor through the same point of the marked
de Rham fiber. Only the source and ambient target charts change.
The two base coordinates may even have different centers. -/
theorem second_transition (hr : ParamStable plots) (hc : C.c a = C'.c a') :
    (fun z => (k'.Z (C.transition C' z)).2) =ᶠ[𝓝 a.val]
      (fun z => B.transition B' (k.Z z).2) := by
  have hx : a.val ∈ C.overlap C' := ⟨a,⟨a',hc.symm⟩,rfl⟩
  have ct : Tendsto (C.transition C') (𝓝 a.val) (𝓝 a'.val) := by
    rw [← C.transition_apply C' a a' hc]
    exact (C.differentiableAt_transition C' hr hx).continuousAt
  filter_upwards [k.reads,ct.eventually k'.reads,(C.open_overlap C').mem_nhds hx]
    with z h h' hz
  obtain ⟨u,w,hu,ez,ew,hw⟩ := h
  obtain ⟨u',w',hu',ez',ew',hw'⟩ := h'
  obtain ⟨p,⟨p',hp⟩,ep⟩ := hz
  have hpu : p = u := Subtype.ext (ep.trans ez.symm)
  have hpu' : p' = u' := Subtype.ext (by rw [ez',← ep,C.transition_apply C' p p' hp.symm])
  subst p p'
  have he : (⟨(H (C.c u)).val,hu⟩ : Part L A T.U) =
      ⟨(H (C'.c u')).val,hu'⟩ :=
    Subtype.ext (congrArg (fun x => (H x).val) hp.symm)
  have hww : B.c w = B'.c w' := by
    rw [he,ew'] at ew
    exact congrArg Subtype.val ew.symm
  rw [hw,hw']
  exact (B.transition_apply B' w w' hww).symm

/-- The differential of the fiber component intertwines the complex
chart transitions even though the comparison map is real smooth. -/
theorem velocity_change (hr : ParamStable plots) (hc : C.c a = C'.c a')
    (v : Coord C.D.dim) :
    (k'.E (fderiv ℂ (C.transition C') a.val v)).2.val =
      fderiv ℂ (B.transition B') b.val (k.E v).2.val := by
  have hx : a.val ∈ C.overlap C' := ⟨a,⟨a',hc.symm⟩,rfl⟩
  have hb : b.val ∈ B.overlap B' := ⟨b,⟨b',(k.same_center k' hc).symm⟩,rfl⟩
  have ds := (C.differentiableAt_transition C' hr hx).hasFDerivAt.restrictScalars ℝ
  have dt := (B.differentiableAt_transition B' (classifying_stable L _) hb).hasFDerivAt.restrictScalars ℝ
  have h₁ := k'.diff.hasFDerivAt.snd
  rw [← C.transition_apply C' a a' hc] at h₁
  have e₁ := h₁.comp a.val ds
  rw [C.transition_apply C' a a' hc] at e₁
  have h₂ := k.diff.hasFDerivAt.snd
  have e₀ : (k.Z a.val).2 = b.val := by rw [k.zero]
  rw [← e₀] at dt
  have e₂ := dt.comp a.val h₂
  rw [e₀] at e₂
  have eq := e₁.unique
    (e₂.congr_of_eventuallyEq (k.second_transition k' hr hc))
  have he := DFunLike.congr_fun eq v
  change (fderiv ℝ k'.Z a'.val (fderiv ℂ (C.transition C') a.val v)).2 =
    fderiv ℂ (B.transition B') b.val (fderiv ℝ k.Z a.val v).2 at he
  rw [k'.velocity,k.velocity] at he
  exact he

variable (k₁ : ProductGerm H T C' a' B' b' r)

theorem first_transition (hr : ParamStable plots) (hc : C.c a = C'.c a') :
    (fun z => (k₁.Z (C.transition C' z)).1) =ᶠ[𝓝 a.val]
      (fun z => (k.Z z).1) := by
  have hx : a.val ∈ C.overlap C' := ⟨a,⟨a',hc.symm⟩,rfl⟩
  have ct : Tendsto (C.transition C') (𝓝 a.val) (𝓝 a'.val) := by
    rw [← C.transition_apply C' a a' hc]
    exact (C.differentiableAt_transition C' hr hx).continuousAt
  filter_upwards [k.reads,ct.eventually k₁.reads,(C.open_overlap C').mem_nhds hx]
    with z h h' hz
  obtain ⟨u,w,hu,ez,ew,hw⟩ := h
  obtain ⟨u',w',hu',ez',ew',hw'⟩ := h'
  obtain ⟨p,⟨p',hp⟩,ep⟩ := hz
  have hpu : p = u := Subtype.ext (ep.trans ez.symm)
  have hpu' : p' = u' := Subtype.ext (by rw [ez',← ep,C.transition_apply C' p p' hp.symm])
  subst p p'
  have he : (⟨(H (C.c u)).val,hu⟩ : Part L A T.U) =
      ⟨(H (C'.c u')).val,hu'⟩ :=
    Subtype.ext (congrArg (fun x => (H x).val) hp.symm)
  rw [hw,hw',he]

theorem base_velocity_change (hr : ParamStable plots) (hc : C.c a = C'.c a')
    (v : Coord C.D.dim) :
    (k₁.E (fderiv ℂ (C.transition C') a.val v)).1 = (k.E v).1 := by
  have hx : a.val ∈ C.overlap C' := ⟨a,⟨a',hc.symm⟩,rfl⟩
  have ds := (C.differentiableAt_transition C' hr hx).hasFDerivAt.restrictScalars ℝ
  have h₁ := k₁.diff.hasFDerivAt.fst
  rw [← C.transition_apply C' a a' hc] at h₁
  have e₁ := h₁.comp a.val ds
  rw [C.transition_apply C' a a' hc] at e₁
  have eq := e₁.unique
    (k.diff.hasFDerivAt.fst.congr_of_eventuallyEq (k.first_transition k₁ hr hc))
  have he := DFunLike.congr_fun eq v
  change (fderiv ℝ k₁.Z a'.val (fderiv ℂ (C.transition C') a.val v)).1 =
    (fderiv ℝ k.Z a.val v).1 at he
  rw [k₁.velocity,k.velocity] at he
  exact he

theorem lift_change (hr : ParamStable plots) (hc : C.c a = C'.c a')
    (μ : Coord (A.baseDimension r)) :
    fderiv ℂ (C.transition C') a.val (k.E.symm (μ,0)) = k₁.E.symm (μ,0) := by
  apply k₁.E.injective
  rw [k₁.E.apply_symm_apply]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [k.base_velocity_change k₁ hr hc,k.E.apply_symm_apply]
  · rw [k.velocity_change k₁ hr hc,k.E.apply_symm_apply]
    exact map_zero _

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.ProductGerm
end
