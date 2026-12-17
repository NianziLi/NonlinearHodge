import ComplexFiberBundle.Geometry.HodgeVariation.RelativeMarking
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]

variable {W V K L : Type*}
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L]
  [ChartedSpace W B] [ChartedSpace V T] [ChartedSpace K Y] [ChartedSpace L Z]
  {m : ∀ z, S ≃ₜ Fiber p z} {n : ∀ t, S ≃ₜ Fiber q t}
  {x : B} {y : T} {f : Fiber p x ≃ₜ Fiber q y}

open NonlinearHodge.PaperGeometry.MultiComplexRegularity

/-- A complex C¹ germ in arbitrary finite dimensional model spaces
is real smooth in the same underlying charts. -/
theorem real_of_c1 [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    {g : B → T} {b : B} (h : ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,V) 1 g b) :
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ g b := by
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let r := chartAt V (g b) ∘ g ∘ (chartAt W b).symm
  have h₁ : ContDiffAt ℂ 1 r (chartAt W b b) := by
    apply contDiffWithinAt_univ.mp
    simpa [r,writtenInExtChartAt,mfld_simps] using (contMDiffAt_iff.mp h).2
  obtain ⟨U,hU,ho,hb⟩ := mem_nhds_iff.mp (h₁.eventually (by simp))
  have ha : AnalyticAt ℂ r (chartAt W b b) := differentiableOn_analyticOnNhd ho
    (fun z hz => ((show ContDiffAt ℂ 1 r z from hU hz).differentiableAt
      (by simp)).differentiableWithinAt) _ hb
  exact contMDiffAt_iff.mpr ⟨h.continuousAt,
    ((ha.contDiffAt (n := ∞)).restrict_scalars ℝ).contDiffWithinAt⟩

theorem real_of_product_c1 [FiniteDimensional ℂ W] [FiniteDimensional ℂ L]
    [FiniteDimensional ℂ K] {g : B × Z → Y} {b : B × Z}
    (h : ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 𝓘(ℂ,K) 1 g b) :
    ContMDiffAt ((𝓘(ℝ,W)).prod (𝓘(ℝ,L))) 𝓘(ℝ,K) ∞ g b := by
  let _ : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  have hc := (contMDiffAt_iff.mp h).2.contDiffAt (by
    apply Filter.mem_of_superset (Filter.univ_mem : Set.univ ∈ _)
    exact fun z _ => ⟨z,rfl⟩)
  have ha {r : W × L → K} {a : W × L} (hr : ContDiffAt ℂ 1 r a) : AnalyticAt ℂ r a := by
    obtain ⟨U,hU,ho,hb⟩ := mem_nhds_iff.mp (hr.eventually (by simp))
    exact differentiableOn_analyticOnNhd ho
      (fun z hz => ((show ContDiffAt ℂ 1 r z from hU hz).differentiableAt
        (by simp)).differentiableWithinAt) _ hb
  exact contMDiffAt_iff.mpr ⟨h.continuousAt,
    (((ha hc).contDiffAt (n := ∞)).restrict_scalars ℝ).contDiffWithinAt⟩

theorem curve_map_of_chart {A C : Type*} [TopologicalSpace A] [TopologicalSpace C]
    [ChartedSpace ℂ A] [ChartedSpace ℂ C] (g : A → C)
    (h : ∀ z, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (chartAt ℂ (g z) ∘ g) z) :
    HolomorphicMap g := by
  intro z
  let r := chartAt ℂ (g z) ∘ g ∘ (chartAt ℂ z).symm
  have hr : ContDiffAt ℂ 1 r (chartAt ℂ z z) := by
    apply contDiffWithinAt_univ.mp
    simpa [r,writtenInExtChartAt,mfld_simps,Function.comp_def] using (contMDiffAt_iff.mp (h z)).2
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((hr.eventually (by simp)).mono fun _ hu => hu.differentiableAt (by simp))

namespace RelativeIso
variable (hm : RegularMark W K o m) (hn : RegularMark V L o n)
    (R : RelativeIso W V K L m n f)

include hm hn in
theorem hol_fiber (b : R.U) : HolomorphicMap (R.iso b) := by
  apply curve_map_of_chart
  intro z
  obtain ⟨h,hh,he⟩ := hn.restrict _ (R.iso b z)
  have hz : p z.val ∈ R.U := z.property.symm ▸ b.property
  have hc := hh.comp_of_eq ((R.hol z.val hz).comp z (hm.inclusion b.val z)) (R.agrees b z)
  apply hc.congr_of_eventuallyEq
  filter_upwards [(R.iso b).continuous.continuousAt.eventually he] with w hw
  change chartAt ℂ (R.iso b z) (R.iso b w) = h (R.map w.val)
  rw [R.agrees b w]
  exact hw.symm

include hm hn in
theorem inv_fiber (b : R.U) : HolomorphicMap (R.iso b).symm := by
  apply curve_map_of_chart
  intro z
  let g := fun v : Fiber q (R.base b.val) => (b.val,v.val)
  have hg : ContMDiff 𝓘(ℂ,ℂ) ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 1 g :=
    contMDiff_const.prodMk (hn.inclusion _)
  obtain ⟨G,hG⟩ := R.back_hol b.val b.property z
  have hback : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,K) 1
      (fun v => ((R.iso b).symm v).val) z := by
    apply (hG.self_of_nhds.1.comp z (hg z)).congr_of_eventuallyEq
    filter_upwards [(hg z).continuousAt.eventually hG] with w hw
    exact ((hw.2 w.property).trans (R.back_agrees b w)).symm
  obtain ⟨h,hh,he⟩ := hm.restrict _ ((R.iso b).symm z)
  apply (hh.comp z hback).congr_of_eventuallyEq
  filter_upwards [(R.iso b).symm.continuous.continuousAt.eventually he] with w hw
  exact hw.symm

end RelativeIso

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
