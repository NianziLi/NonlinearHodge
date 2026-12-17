import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCurveBase
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section
open Set Filter
open scoped Topology
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X U : Type*} [TopologicalSpace U]

/-- A section through each point, holomorphic as tested by the original
analytic families and their invariant functions. -/
def ChartSections (r : Plots X) (p : X → U) (M : ComplexBase U) : Prop :=
  ∀ z : X, ∃ (W : Set U) (_ : IsOpen W) (hz : p z ∈ W) (σ : W → X),
    σ ⟨p z,hz⟩ = z ∧ (∀ t, p (σ t) = t.val) ∧
    ∀ (P : Parameter) (a : P.Pts → W), M.plots P (fun t => (a t).val) →
      Saturated r P (fun t => σ (a t))

variable {r : Plots X} {p : X → U} {M : ComplexBase U}

private def sectionDomain {n : ℕ} (W : Set (Coord n)) (h : IsOpen W) : Parameter where
  dim := n
  region := W
  region_analytic := by
    intro x hx
    exact ⟨W,h,hx,1,fun _ => 0,by fun_prop,fun _ ht => ⟨fun _ => rfl,fun _ => ht⟩⟩

private theorem section_parameter (M : ComplexBase U) {s : U} {W : Set U}
    (ho : IsOpen W) (hs : s ∈ W) :
    ∃ (V : Set (Coord (M.dim s))) (hV : IsOpen V) (hx : M.c s s ∈ V)
      (b : V → W), M.plots (sectionDomain V hV) (fun t => (b t).val) ∧
      b ⟨M.c s s,hx⟩ = ⟨s,hs⟩ ∧ ∀ t, M.c s (b t).val = t.val := by
  let a := M.c s
  have ha : s ∈ a.source := M.mem s
  let V := a.target ∩ a.symm ⁻¹' W
  have hV : IsOpen V := a.symm.isOpen_inter_preimage ho
  have hx : M.c s s ∈ V :=
    ⟨a.map_source ha,show a.symm (a s) ∈ W by rw [a.left_inv ha]; exact hs⟩
  let b := fun t : V => (⟨a.symm t.val,t.property.2⟩ : W)
  refine ⟨V,hV,hx,b,?_,Subtype.ext (a.left_inv ha),fun t => a.right_inv t.property.1⟩
  refine ⟨a.symm.continuousOn.comp_continuous continuous_subtype_val
    (fun t => t.property.1),?_⟩
  intro t i hi
  have hU := a.symm.isOpen_inter_preimage (M.c i).open_source
  refine ⟨(M.c i) ∘ a.symm,?_,Eventually.of_forall (fun _ => rfl)⟩
  filter_upwards [hU.eventually_mem (show t.val ∈ a.target ∩ a.symm ⁻¹' (M.c i).source from
    ⟨t.property.1,hi⟩)] with z hz
  exact M.change s i z hz.1 hz.2

private theorem section_lift {P : Parameter} (hP : IsOpen P.region)
    (x : P.Pts) {q : P.Pts → Prop} (hq : ∀ᶠ t in 𝓝 x, q t) :
    ∀ᶠ z in 𝓝 x.val, ∃ t : P.Pts, t.val = z ∧ q t := by
  have hh := hP.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hq
  exact (eventually_iff.mpr hh).mono fun _ ⟨t,ht,he⟩ => ⟨t,he,ht⟩

/-- Read a holomorphic section in an arbitrary smooth quotient chart.
The base chart may have nonzero coordinate at its marked point. -/
theorem chart_section (hr : ParamStable r) (hs : ChartSections r p M)
    (C : GeometricChart r) (x : C.D.Pts) :
    let s := p (C.c x)
    ∃ g : Coord (M.dim s) → Coord C.D.dim, g (M.c s s) = x.val ∧
      DifferentiableAt ℂ g (M.c s s) ∧
      ∀ᶠ z in 𝓝 (M.c s s), ∃ v : C.D.Pts, v.val = g z ∧ M.c s (p (C.c v)) = z := by
  intro s
  obtain ⟨U,hU,h₀,σ,hx,hp,hσ⟩ := hs (C.c x)
  obtain ⟨W,hW,hm,b,hb,he,hcoord⟩ := section_parameter M hU h₀
  let P := sectionDomain W hW
  let t : P.Pts := ⟨M.c s s,hm⟩
  let q := fun t : P.Pts => σ (b t)
  have hq : Saturated r P q := hσ P b hb
  have ht : q t = C.c x := (congrArg σ he).trans hx
  have ho := saturated_preimage_open C.open_range hq
  let V := q ⁻¹' range C.c
  let R := paramPart P V ho
  let u : R.Pts := ⟨t.val,t,⟨x,ht.symm⟩,rfl⟩
  have hR : IsOpen R.region := hW.isOpenEmbedding_subtypeVal.isOpenMap _ ho
  obtain ⟨a,ha,ea⟩ := C.inverse_on_plot hr hq
  obtain ⟨g,hg,eg⟩ := ha.2 u
  have ha₀ : a u = x := C.inj ((ea u).trans ht)
  refine ⟨g,eg.self_of_nhds.trans (congrArg Subtype.val ha₀),
    hg.self_of_nhds,?_⟩
  filter_upwards [section_lift hR u eg] with z hz
  obtain ⟨v,rfl,hv⟩ := hz
  refine ⟨a v,hv.symm,?_⟩
  rw [ea,show p (q (pin P V ho v)) = _ from hp (b (pin P V ho v))]
  exact hcoord (pin P V ho v)

/-- Local holomorphic sections supply a right inverse to the differential
of the base projection in every smooth quotient chart. -/
theorem chart_projection (hr : ParamStable r)
    (hp : ∀ T q, Saturated r T q → M.plots T (p ∘ q))
    (hs : ChartSections r p M) (C : GeometricChart r) (x : C.D.Pts) :
    ∃ P : Coord C.D.dim → Coord (M.dim (p (C.c x))),
      AnalyticAt ℂ P x.val ∧ Function.Surjective (fderiv ℂ P x.val) ∧
      ∀ᶠ z in 𝓝 x.val, ∃ v : C.D.Pts, v.val = z ∧
        p (C.c v) ∈ (M.c (p (C.c x))).source ∧
        P z = M.c (p (C.c x)) (p (C.c v)) := by
  let s := p (C.c x)
  have h := hp C.D C.c C.saturated
  obtain ⟨P,hP,eP⟩ := h.2 x s (M.mem s)
  have hc := (h.1.continuousAt (x := x)).eventually ((M.c s).open_source.eventually_mem (M.mem s))
  have he : ∀ᶠ z in 𝓝 x.val, ∃ v : C.D.Pts, v.val = z ∧
      p (C.c v) ∈ (M.c s).source ∧ P z = M.c s (p (C.c v)) := by
    filter_upwards [section_lift C.openD x (hc.and eP)] with z hz
    obtain ⟨v,rfl,hv⟩ := hz
    exact ⟨v,rfl,hv⟩
  refine ⟨P,?_,?_,he⟩
  · obtain ⟨V,hv,ho,hx⟩ := _root_.mem_nhds_iff.mp hP
    exact differentiableOn_analyticOnNhd ho (f := P)
      (fun _ hy => (hv hy).differentiableWithinAt) _ hx
  · obtain ⟨g,hg,dg,eg⟩ := chart_section hr hs C x
    have ht : Tendsto g (𝓝 (M.c s s)) (𝓝 x.val) := by rw [← hg]; exact dg.continuousAt.tendsto
    have hcomp : P ∘ g =ᶠ[𝓝 (M.c s s)] id := by
      filter_upwards [ht.eventually he,eg] with z hz hz'
      obtain ⟨v,hv,_,hv'⟩ := hz
      obtain ⟨u,hu,hu'⟩ := hz'
      have e : v = u := Subtype.ext (hv.trans hu.symm)
      subst v
      exact hv'.trans hu'
    have dP : DifferentiableAt ℂ P (g (M.c s s)) := by rw [hg]; exact hP.self_of_nhds
    have de := (dP.hasFDerivAt.comp (M.c s s) dg.hasFDerivAt).fderiv
    rw [hcomp.fderiv_eq,fderiv_id,hg] at de
    exact fun v => ⟨fderiv ℂ g (M.c s s) v,(DFunLike.congr_fun de v).symm⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
