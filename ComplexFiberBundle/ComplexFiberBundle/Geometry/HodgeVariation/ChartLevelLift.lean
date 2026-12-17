import ComplexFiberBundle.Geometry.HodgeVariation.AmbientParameterGerms
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCurveBase
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X Y U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {r : Plots X} {s : Plots Y} {M : ComplexBase U} {N : ComplexBase B}
    {p : X → U} {q : Y → B} {φ : U → B} {H : X → Y} {G : Y → U → X}

theorem chart_lift (hr : ParamStable r) (C : GeometricChart r) {T : Parameter}
    {v : T.Pts → X} (hv : Saturated r T v)
    (t : T.Pts) (x : C.D.Pts) (hx : v t = C.c x) :
    ∃ f : Coord T.dim → Coord C.D.dim, f t.val = x.val ∧ AnalyticAt ℂ f t.val ∧
      ∀ᶠ z in 𝓝 t, f z.val ∈ C.D.region ∧ C.c (ret x (f z.val)) = v z := by
  let W := v ⁻¹' range C.c
  have hW : IsOpen W := saturated_preimage_open C.open_range hv
  have ht : t ∈ W := ⟨x,hx.symm⟩
  let D := paramPart T W hW
  let a : D.Pts := ⟨t.val,t,ht,rfl⟩
  obtain ⟨k,hk,ek⟩ := C.inverse_on_plot hr hv
  obtain ⟨f,hf,ef⟩ := hk.2 a
  have hka : k a = x := C.inj ((ek a).trans hx)
  have hd : ∀ᶠ z in 𝓝 t.val, DifferentiableAt ℂ f z := hf
  obtain ⟨V,hV,ho,hm⟩ := mem_nhds_iff.mp hd
  refine ⟨f,ef.self_of_nhds.trans (congrArg Subtype.val hka),
    differentiableOn_analyticOnNhd ho (fun z hz => (hV hz).differentiableWithinAt) _ hm,?_⟩
  obtain ⟨A,hA,oA,mA⟩ := mem_nhds_iff.mp ef
  obtain ⟨R,hR,eR⟩ := isOpen_induced_iff.mp oA
  have ha : t.val ∈ R := by
    change a ∈ Subtype.val ⁻¹' R
    rwa [eR]
  have hc : ContinuousAt (fun z : T.Pts => z.val) t := continuous_subtype_val.continuousAt
  filter_upwards [hW.mem_nhds ht,hc.eventually (hR.eventually_mem ha)] with z hz hz'
  let u : D.Pts := ⟨z.val,z,hz,rfl⟩
  have hu : f z.val = (k u).val := hA (show u ∈ A by rw [← eR]; exact hz')
  rw [hu,ret_val]
  exact ⟨(k u).property,ek u⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {m : ℕ}

/-- Use the analytic zero locus itself as a reduced test space. This
recovers an ambient holomorphic germ even when the given map is only
defined along the locus. -/
theorem level_lift (hr : ParamStable r) (C : GeometricChart r)
    (x : C.D.Pts) {a : E} (v : E → X) (hx : v a = C.c x)
    {F : E → Coord m} (hF : AnalyticAt ℂ F a) (h₀ : F a = 0)
    {L : E → Prop} (hL : ∀ᶠ z in 𝓝 a, L z)
    (hp : ∀ (T : Parameter) (w : T.Pts → E),
      (∀ t, ParamAt T w t) → (∀ t, L (w t)) → (∀ t, F (w t) = 0) →
      Saturated r T (v ∘ w)) :
    ∃ f : E → Coord C.D.dim, f a = x.val ∧ AnalyticAt ℂ f a ∧
      ∀ᶠ z in 𝓝 a, F z = 0 → f z ∈ C.D.region ∧ C.c (ret x (f z)) = v z := by
  let d := Module.finrank ℂ E
  let e : E ≃L[ℂ] Coord d := ContinuousLinearEquiv.ofFinrankEq (by simp [Coord,d])
  have hc : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by
    simpa only [ContinuousAt,e.symm_apply_apply] using e.symm.continuousAt (x := e a)
  obtain ⟨W,hW,oW,mW⟩ := mem_nhds_iff.mp (hc.eventually (hL.and hF.eventually_analyticAt))
  let A := {z ∈ W | F (e.symm z) = 0}
  have hA : AnalyticLocus A := by
    intro z hz
    exact ⟨W,oW,hz.1,m,F ∘ e.symm,fun y hy =>
      ((hW hy).2.differentiableAt.comp y e.symm.differentiableAt).differentiableWithinAt,
      fun _ hy => ⟨And.right,fun h => ⟨hy,h⟩⟩⟩
  let T : Parameter := ⟨d,A,hA⟩
  let t : T.Pts := ⟨e a,mW,by rwa [e.symm_apply_apply]⟩
  let w : T.Pts → E := fun z => e.symm z.val
  have hw : Saturated r T (v ∘ w) :=
    hp T w (fun _ => ⟨e.symm,Eventually.of_forall fun _ => e.symm.differentiableAt,
      Eventually.of_forall fun _ => rfl⟩) (fun z => (hW z.property.1).1)
      (fun z => z.property.2)
  have hvt : (v ∘ w) t = C.c x := by
    change v (e.symm (e a)) = _
    rwa [e.symm_apply_apply]
  obtain ⟨g,hg,dg,eg⟩ := chart_lift hr C hw t x hvt
  have ha : AnalyticAt ℂ g (e a) := dg
  refine ⟨g ∘ e,hg,ha.comp (e.analyticAt _),?_⟩
  obtain ⟨B,hB,oB,mB⟩ := mem_nhds_iff.mp eg
  obtain ⟨R,hR,eR⟩ := isOpen_induced_iff.mp oB
  have hr' : e a ∈ R := by
    change t ∈ Subtype.val ⁻¹' R
    rwa [eR]
  filter_upwards [e.continuousAt.eventually (oW.eventually_mem mW),
    e.continuousAt.eventually (hR.eventually_mem hr')] with z hz hz'
  intro h
  let u : T.Pts := ⟨e z,hz,by rwa [e.symm_apply_apply]⟩
  have eq : w u = z := e.symm_apply_apply _
  exact ⟨(hB (show u ∈ B by rw [← eR]; exact hz')).1,
    (hB (show u ∈ B by rw [← eR]; exact hz')).2.trans (congrArg v eq)⟩

theorem chart_param (C : GeometricChart r) (x : C.D.Pts)
    {T : Parameter} {w : T.Pts → Coord C.D.dim} (hw : ∀ t, ParamAt T w t)
    (hm : ∀ t, w t ∈ C.D.region) :
    Saturated r T (fun t => C.c (ret x (w t))) := by
  let k := fun t => ret x (w t)
  have he : (fun t => (k t).val) = w := funext fun t => val_ret x (hm t)
  have hc : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨f,hf,ef⟩ := hw t
    exact (hf.self_of_nhds.continuousAt.comp
      (continuous_subtype_val.continuousAt (x := t))).congr ef
  have h : ParamHol T C.D k := by
    have hc' : Continuous (fun t => (k t).val) := he.symm ▸ hc
    exact ⟨hc'.subtype_mk (fun t => (k t).property),by rw [he]; exact hw⟩
  exact Descent.stable r C.D T C.c k C.saturated h

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
