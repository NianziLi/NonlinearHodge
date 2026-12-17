import ComplexFiberBundle.Geometry.HodgeVariation.MarkedRelativeHiggs
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section

open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Rechart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {D : Parameter} {G Z η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]


open NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable {x : Loc D} {u : Loc D → ℂ}

def lift (u : Loc D → ℂ) (p : Loc D) : Loc D := (u p,p.2)

def jacobian (u : Loc D → ℂ) (p : Loc D) : ℂ :=
  deriv (fun z => u (z,p.2)) p.1

theorem curve_partial (h : jointAt u x) :
    HasDerivAt (fun z => u (z,x.2)) (jacobian u x) x.1 := by
  obtain ⟨f,hf,he⟩ := h
  have hc : Tendsto (fun z => (z,x.2)) (𝓝 x.1) (𝓝 x) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have h' : DifferentiableAt ℂ (fun z => f (z,x.2.val)) x.1 :=
    hf.self_of_nhds.comp x.1 (differentiableAt_id.prodMk (differentiableAt_const _))
  exact (h'.congr_of_eventuallyEq (hc.eventually he)).hasDerivAt

theorem lift_cont (h : jointAt u x) : ContinuousAt (lift u) x := by
  obtain ⟨f,hf,he⟩ := h
  have hl : ContinuousAt u x :=
    (hf.self_of_nhds.continuousAt.comp (f := fun p : Loc D => (p.1,p.2.val))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt)
        |>.congr (he.mono fun _ h => h.symm)
  exact hl.prodMk continuousAt_snd

theorem pull (h : jointAt u x) {v : Loc D → Z} (hv : jointAt v (lift u x)) :
    jointAt (v ∘ lift u) x := by
  have hc := lift_cont h
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := hv
  let L := fun p : ℂ × Coord D.dim => (f p,p.2)
  have hL : ∀ᶠ y in 𝓝 (x.1,x.2.val), DifferentiableAt ℂ L y :=
    hf.mono fun _ h => h.prodMk differentiableAt_snd
  have he : L (x.1,x.2.val) = ((lift u x).1,(lift u x).2.val) :=
    Prod.ext ef.self_of_nhds.symm rfl
  rw [← he] at hg
  refine ⟨g ∘ L,?_,?_⟩
  · filter_upwards [hL,hL.self_of_nhds.continuousAt.eventually hg] with y hy hy'
    exact hy'.comp y hy
  filter_upwards [hc.eventually eg,ef] with y hy he'
  change v (lift u y) = g (f (y.1,y.2.val),y.2.val)
  rw [← he']
  exact hy

omit [Group G] in
theorem pullGroup (h : jointAt u x) {H : Charts G Z η} {v : Loc D → G}
    (hv : jointGroupAt H v (lift u x)) :
    jointGroupAt H (v ∘ lift u) x :=
  ⟨hv.1.comp (lift_cont h),fun j hj => pull h (hv.2 j hj)⟩

theorem jacobian_hol (h : jointAt u x) : jointAt (jacobian u) x := by
  obtain ⟨f,hf,he⟩ := h
  let v : ℂ × Coord D.dim := (1,0)
  refine ⟨fun w => fderiv ℂ f w v,?_,?_⟩
  · obtain ⟨W,hW,ho,hx⟩ := _root_.mem_nhds_iff.mp hf
    have hd : DifferentiableOn ℂ f W := fun z hz => (hW hz).differentiableWithinAt
    have ha := differentiableOn_analyticOnNhd ho hd
    filter_upwards [ho.mem_nhds hx] with z hz
    exact ((ha z hz).fderiv.differentiableAt).clm_apply (differentiableAt_const _)
  have hc : ContinuousAt (fun p : Loc D => (p.1,p.2.val)) x :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  filter_upwards [hc.eventually hf,eventually_eventually_nhds.mpr he] with p hp h'
  have ht : Tendsto (fun z => (z,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hz : HasDerivAt (fun z : ℂ => (z,p.2.val)) v p.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  exact ((hp.hasFDerivAt.comp_hasDerivAt p.1 hz).congr_of_eventuallyEq
    (ht.eventually h')).deriv

theorem weighted (h : jointAt u x) {v : Loc D → Z} (hv : jointAt v (lift u x)) :
    jointAt (fun p => jacobian u p • v (lift u p)) x := by
  obtain ⟨f,hf,ef⟩ := jacobian_hol h
  obtain ⟨g,hg,eg⟩ := pull h hv
  refine ⟨fun p => f p • g p,?_,?_⟩
  · filter_upwards [hf,hg] with y hy hy'
    exact hy.smul hy'
  filter_upwards [ef,eg] with y hy hy'
  exact congrArg₂ (· • ·) hy hy'

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Rechart
end
