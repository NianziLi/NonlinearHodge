import ComplexFiberBundle.Geometry.PeriodMaps.PeriodProductGerms

noncomputable section
open Set Filter
open scoped Topology

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] (g : T → S) (t : T)

variable (i j : I) (hi : g t ∈ (V.ch i).base.source) (hj : g t ∈ (V.ch j).base.source)
  (hc : ContinuousAt g t)
  (hg : ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ (fun y => (V.ch i).base (g y)) u)

include hi hj hc hg in
theorem base_hol_change :
    ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ (fun y => (V.ch j).base (g y)) u := by
  have hs := hc.eventually_mem ((V.ch i).base.open_source.mem_nhds hi)
  filter_upwards [hg,hs.eventually_nhds,
      hc.eventually_mem ((V.ch j).base.open_source.mem_nhds hj)] with u hu hs' hj'
  have hm := (V.ch i).base.map_source hs'.self_of_nhds
  have ht : (V.ch i).base.symm ((V.ch i).base (g u)) ∈ (V.ch j).base.source := by
    rw [(V.ch i).base.left_inv hs'.self_of_nhds]
    exact hj'
  apply ((V.baseHol i j _ hm ht).comp u hu).congr_of_eventuallyEq
  filter_upwards [hs'] with z hz
  simp only [Function.comp_apply,(V.ch i).base.left_inv hz]

include hi hj hc hg in
theorem inverseB_change {v : T → D k} (hv : ∀ᶠ u in 𝓝 t, DifferentiableAt ℂ v u) :
    let w := fun u => (V.ch j).bb (g u) (((V.ch i).bb (g u)).symm (v u))
    (∀ᶠ u in 𝓝 t, DifferentiableAt ℂ w u) ∧ V.inverseB g i v =ᶠ[𝓝 t] V.inverseB g j w := by
  intro w
  let b := V.inverseB g i v
  have h := V.inverseB_hol g t i hi hc hg hv
  have h₁ := hc.eventually_mem ((V.ch i).base.open_source.mem_nhds hi)
  have h₂ := hc.eventually_mem ((V.ch j).base.open_source.mem_nhds hj)
  have hs : ∀ᶠ u in 𝓝 t, b u ∈ (V.ch j).coord.source ∧
      (V.ch j).coord (b u) = ((V.ch j).base (g u),w u) := by
    filter_upwards [h,h₁,h₂] with u hu hui huj
    have hb : (b u).base = g u := hu.2.1
    have hiu : (b u).base ∈ (V.ch i).base.source := hb.symm ▸ hui
    have hju : (b u).base ∈ (V.ch j).base.source := hb.symm ▸ huj
    have he : (V.ch i).coord (b u) = ((V.ch i).base (g u),v u) := hu.2.2
    rw [(V.ch i).coord_eq _ hiu,hb] at he
    have he' : (V.ch i).bb (g u) (b u).val = v u := congrArg Prod.snd he
    refine ⟨((V.ch j).source_iff _).mpr hju,?_⟩
    rw [(V.ch j).coord_eq _ hju,hb]
    simp only [w,← he',ContinuousLinearEquiv.symm_apply_apply]
  constructor
  · filter_upwards [h,hs.eventually_nhds] with u hu hs'
    apply (hu.1.2 j hs'.self_of_nhds.1).snd.congr_of_eventuallyEq
    exact hs'.mono fun _ hz => congrArg Prod.snd hz.2.symm
  · filter_upwards [hs] with u hu
    change b u = (V.ch j).coord.symm ((V.ch j).base (g u),w u)
    rw [← hu.2,(V.ch j).coord.left_inv hu.1]

/-- The B-frame change preserves the projected analytic germ. -/
theorem projectGerm_change (a : ↥(vectorGerms t (D k))) :
    ∃ b : ↥(vectorGerms t (D k)),
      b.val = Germ.map₂ (fun s v => (V.ch j).bb s (((V.ch i).bb s).symm v))
        (Germ.ofFun g) a.val ∧
      V.projectGerm g t i hi hc hg a =
        V.projectGerm g t j hj hc (V.base_hol_change g t i j hi hj hc hg) b := by
  obtain ⟨v,ev,hv⟩ := a.property
  let w := fun u => (V.ch j).bb (g u) (((V.ch i).bb (g u)).symm (v u))
  obtain ⟨hw,he⟩ := V.inverseB_change g t i j hi hj hc hg hv
  refine ⟨⟨Germ.ofFun w,w,rfl,hw⟩,?_,Subtype.ext ?_⟩
  · rw [← ev]
    rfl
  · rw [projectGerm_val,projectGerm_val,← ev]
    change Germ.ofFun (l := 𝓝 t) (orbitMap V.fiber ∘ V.inverseB g i v) =
      Germ.ofFun (orbitMap V.fiber ∘ V.inverseB g j w)
    exact Germ.coe_eq.mpr (he.mono fun _ h => congrArg (orbitMap V.fiber) h)

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
end
