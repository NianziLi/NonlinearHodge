import ComplexFiberBundle.Geometry.HodgeVariation.OpenSmoothFiberLocus
import ComplexFiberBundle.Geometry.HodgeVariation.SectionProjection

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open Marked Marked.FamilyParam
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


namespace FiniteSlices
open Unramified

private theorem section_at_zero {m n : ℕ} {P : Coord n → Coord m}
    (hp : AnalyticAt ℂ P 0)
    (hs : Function.Surjective (fderiv ℂ P 0)) :
    ∃ f : Coord m → Coord n, f (P 0) = 0 ∧ AnalyticAt ℂ f (P 0) ∧
      (∀ᶠ z in 𝓝 (P 0), P (f z) = z) := by
  let L := fderiv ℂ P 0
  obtain ⟨R,hR⟩ := L.exists_rightInverse_of_surjective (L.range_eq_top_of_surjective hs)
  have hr (y : Coord m) : L (R y) = y := DFunLike.congr_fun hR y
  obtain ⟨T,S,_,hS,_,ha,_,_,hz,he⟩ :=
    straighten_level hp L hp.differentiableAt.hasFDerivAt R hr
  let u := fun z => R (z - P 0)
  have hu : u (P 0) = 0 := by simp [u]
  have ha' : AnalyticAt ℂ u (P 0) :=
    (R.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  refine ⟨S ∘ u,by rw [Function.comp_apply,hu,hS],
    (show AnalyticAt ℂ S (u (P 0)) by rwa [hu]).comp ha',?_⟩
  have ht : Tendsto u (𝓝 (P 0)) (𝓝 0) := by
    have h := ha'.continuousAt.tendsto
    rw [hu] at h
    exact h
  filter_upwards [ht.eventually hz] with z h
  have hh := he (S (u z))
  rw [h,show L (u z) = z - P 0 from hr _] at hh
  exact (sub_left_inj.mp hh).symm

variable {X Y B : Type*} [TopologicalSpace B]
    (O : FiniteSlices X) (p : X → B) (N : ComplexBase B)

theorem chart_section_at (i : O.I)
    (hp : N.plots (O.dom i) (p ∘ O.w i))
    (hs : Function.Surjective
      (fderiv ℂ (fun z => N.c (p (O.label i 0)) (p (O.label i z))) 0))
    (V : Set X) (hV : PlotOpen O.maps V) (hx : O.label i 0 ∈ V) :
    let b := p (O.label i 0)
    ∃ (W : Set B) (_ : IsOpen W) (hw : b ∈ W) (σ : W → (O.dom i).Pts),
      σ ⟨b,hw⟩ = O.center i ∧ (∀ t, O.w i (σ t) ∈ V) ∧
      (∀ t, p (O.w i (σ t)) = t.val) ∧
      ∀ (T : Parameter) (a : T.Pts → W), N.plots T (fun t => (a t).val) →
        ParamHol T (O.dom i) (σ ∘ a) := by
  intro b
  let e := N.c b
  let P := fun z => e (p (O.label i z))
  obtain ⟨f,hf,haf,hel⟩ := section_at_zero (O.fiber_locus_base_analytic p N i hp) hs
  have hb : b ∈ e.source := N.mem b
  have hu : ∀ᶠ u in 𝓝 (0 : Coord (O.d i)), u ∈ O.U i ∧
      O.label i u ∈ V ∧ p (O.label i u) ∈ e.source := by
    have hv : ∀ᶠ t in 𝓝 (O.center i), O.w i t ∈ V ∧ p (O.w i t) ∈ e.source :=
      ((hV _ _ (O.uniformizer i)).eventually_mem hx).and
        (hp.1.continuousAt.eventually (e.open_source.eventually_mem hb))
    have hm := (O.op i).isOpenMap_subtype_val.image_mem_nhds hv
    filter_upwards [hm] with u hu'
    obtain ⟨t,h,rfl⟩ := hu'
    exact ⟨t.property,h⟩
  have ht : Tendsto f (𝓝 (e b)) (𝓝 0) := by
    have h := haf.continuousAt.tendsto
    rw [hf] at h
    exact h
  have hn : ∀ᶠ z in 𝓝 (e b), (f z ∈ O.U i ∧ O.label i (f z) ∈ V ∧
      p (O.label i (f z)) ∈ e.source) ∧ AnalyticAt ℂ f z ∧ P (f z) = z :=
    (ht.eventually hu).and (haf.eventually_analyticAt.and hel)
  have he : ContinuousAt e b := e.continuousAt hb
  obtain ⟨W,hW,ho,hw⟩ := _root_.mem_nhds_iff.mp
    ((e.open_source.eventually_mem hb).and (he.eventually hn))
  let σ : W → (O.dom i).Pts := fun z => ⟨f (e z.val),(hW z.property).2.1.1⟩
  refine ⟨W,ho,hw,σ,Subtype.ext hf,fun z => (hW z.property).2.1.2.1,
    fun z => e.injOn (hW z.property).2.1.2.2 (hW z.property).1 (hW z.property).2.2.2,?_⟩
  intro T a ha
  have hm (t : T.Pts) : ParamAt T (fun z => (σ (a z)).val) t := by
    obtain ⟨g,hg,eg⟩ := ha.2 t b (hW (a t).property).1
    have hg' : g t.val = e (a t).val := eg.self_of_nhds
    have hh : AnalyticAt ℂ f (g t.val) := by rw [hg']; exact (hW (a t).property).2.2.1
    refine ⟨f ∘ g,?_,eg.mono fun _ h => congrArg f h⟩
    filter_upwards [hg,hg.self_of_nhds.continuousAt.eventually hh.eventually_analyticAt]
      with z hz hv using hv.differentiableAt.comp z hz
  refine ⟨continuous_iff_continuousAt.mpr ?_,hm⟩
  intro t
  obtain ⟨g,hg,eg⟩ := hm t
  have hc : ContinuousAt (fun z : T.Pts => g z.val) t :=
    hg.self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt
  exact tendsto_subtype_rng.mpr (hc.congr eg)

end FiniteSlices

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
