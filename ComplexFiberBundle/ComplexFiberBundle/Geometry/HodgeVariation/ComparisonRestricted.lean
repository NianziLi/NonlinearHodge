import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonSpeedInverse

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

namespace Comparison

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D}



variable {U : Set S} (H : D ≃ Part L A U) (p : D → S)
    (ho : ∀ z, (H z).val.val.1 = p z)

def withinPart (u : ↥U) : {z : D // p z = u.val} ≃ FiberSpace L (curveCoordinates A) u.val where
  toFun z := ⟨(H z.val).val,(ho z.val).trans z.property⟩
  invFun y := ⟨H.symm ⟨y.val,by rw [y.property];exact u.property⟩,by
    rw [← ho,H.apply_symm_apply]
    exact y.property⟩
  left_inv z := Subtype.ext (H.symm_apply_apply z.val)
  right_inv y := Subtype.ext (congrArg (fun a : Part L A U => a.val)
    (H.apply_symm_apply ⟨y.val,by rw [y.property];exact u.property⟩))

/-- Both directions refer to the original quotient charts, with no
choice of charts on the open subspace of the target. -/
def SmoothInCharts (plots : Plots D) : Prop :=
  ∀ (C : GeometricChart plots) (x : C.D.Pts)
    (B : QuotientChart L (curveCoordinates A)) (y : B.D.Pts),
    chartPoint B y = (H (C.c x)).val →
    ∃ (F : Coord C.D.dim → Coord B.D.dim) (G : Coord B.D.dim → Coord C.D.dim),
      F x.val = y.val ∧ G y.val = x.val ∧
      ContDiffAt ℝ ∞ F x.val ∧ ContDiffAt ℝ ∞ G y.val ∧
      Function.Bijective (fderiv ℝ F x.val) ∧
      Presents (fun z => (H z).val) C B x F ∧
      ∀ᶠ z in 𝓝 y.val, ∃ (v : B.D.Pts) (u : C.D.Pts),
        v.val = z ∧ u.val = G z ∧ (H (C.c u)).val = chartPoint B v

theorem smooth_inverse_in_charts
    (C : GeometricChart plots) (x : C.D.Pts)
    (B : QuotientChart L (curveCoordinates A)) (y : B.D.Pts)
    (F : Coord C.D.dim → Coord B.D.dim)
    (hc : F x.val = y.val) (hf : ContDiffAt ℝ ∞ F x.val)
    (he : Presents (fun z => (H z).val) C B x F)
    (hb : Function.Bijective (fderiv ℝ F x.val)) :
    ∃ G : Coord B.D.dim → Coord C.D.dim, G y.val = x.val ∧
      ContDiffAt ℝ ∞ G y.val ∧
      ∀ᶠ z in 𝓝 y.val, ∃ (v : B.D.Pts) (u : C.D.Pts),
        v.val = z ∧ u.val = G z ∧ (H (C.c u)).val = chartPoint B v := by
  let e := (LinearEquiv.ofBijective (fderiv ℝ F x.val).toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt F (e : Coord C.D.dim →L[ℝ] Coord B.D.dim) x.val :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have ha := hf.hasStrictFDerivAt hd (by simp)
  let g := (ha.toOpenPartialHomeomorph F).symm
  have hg : ContDiffAt ℝ ∞ g (F x.val) := hf.to_localInverse hd (by simp)
  have hg₀ : g (F x.val) = x.val :=
    (ha.toOpenPartialHomeomorph F).left_inv ha.mem_toOpenPartialHomeomorph_source
  have hR : ∀ᶠ z in 𝓝 (F x.val), F (g z) = z :=
    g.eventually_left_inverse ha.image_mem_toOpenPartialHomeomorph_target
  rw [hc] at hg₀ hg hR
  have ht : Tendsto g (𝓝 y.val) (𝓝 x.val) := hg₀ ▸ hg.continuousAt.tendsto
  refine ⟨g,hg₀,hg,?_⟩
  filter_upwards [ht.eventually he,hR] with z hz hz'
  obtain ⟨a,b,ha,hb',h⟩ := hz
  exact ⟨b,a,hb'.trans hz',ha,h⟩

theorem homeomorphism_in_part (hs : SmoothInCharts H plots)
    (hD : ∀ z, ∃ C : GeometricChart plots, z ∈ range C.c) :
    letI := familyTopology plots
    ∃ e : D ≃ₜ Part L A U, e.toEquiv = H := by
  classical
  letI := familyTopology plots
  have ht (z : D) : ContinuousAt H z ∧ ContinuousAt H.symm (H z) := by
    obtain ⟨C,x,rfl⟩ := hD z
    obtain ⟨B,y,hy⟩ := (H (C.c x)).val.property
    have h : (H (C.c x)).val = chartPoint B y := Subtype.ext hy.symm
    obtain ⟨F,G,hc,hd,hF,hG,_,he,hi⟩ := hs C x B y h.symm
    have ho₁ : Topology.IsOpenEmbedding C.c := chart_embedding C
    constructor
    · have hc' : ContinuousAt (fun t => (H t).val) (C.c x) :=
        chart_cont B.openD ho₁ (chartPoint_open B).continuous h hc hF.continuousAt he
      exact tendsto_subtype_rng.mpr hc'
    · let g := fun z : SmoothPart L (curveCoordinates A) =>
        if h : z.val.1 ∈ U then H.symm ⟨z,h⟩ else C.c x
      have hg (a : D) : g (H a).val = a := by
        simp only [g,dite_eq_left (H a).property,Subtype.coe_eta,H.symm_apply_apply]
      have hg' : ContinuousAt g (chartPoint B y) := by
        refine chart_cont C.openD (chartPoint_open B) ho₁.continuous
          (show g (chartPoint B y) = C.c x by rw [← h,hg]) hd hG.continuousAt ?_
        filter_upwards [hi] with u hu
        obtain ⟨v,w,hv,hw,he⟩ := hu
        exact ⟨v,w,hv,hw,by rw [← he,hg]⟩
      rw [← h] at hg'
      have eq : (H.symm : Part L A U → D) = g ∘ Subtype.val := by
        funext v
        obtain ⟨z,rfl⟩ := H.surjective v
        rw [H.symm_apply_apply,Function.comp_apply,hg]
      rw [eq]
      exact hg'.comp continuous_subtype_val.continuousAt
  refine ⟨⟨H,continuous_iff_continuousAt.mpr (fun z => (ht z).1),?_⟩,rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨z,rfl⟩ := H.surjective y
  exact (ht z).2

end Comparison
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
