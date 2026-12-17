import ComplexFiberBundle.Geometry.HodgeVariation.RegularTrial

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι} {M : Cover D B κ} (T : M.Embeddings) (b : T.base)

set_option maxHeartbeats 2400000

def centered : OpenPartialHomeomorph T.base B :=
  (chartAt B b).transHomeomorph (Homeomorph.subRight b.val)

theorem centered_holomorphic (a : T.base) :
    ContMDiffAt 𝓘(ℂ,B) 𝓘(ℂ,B) 1 (T.centered b) a := by
  have h : ContDiffAt ℂ 1 (T.centered b ∘ (chartAt B a).symm) (chartAt B a a) := by
    have hm : ContDiffAt ℂ 1 (fun z : B => z - b.val) (chartAt B a a) :=
      contDiffAt_id.sub contDiffAt_const
    apply hm.congr_of_eventuallyEq
    filter_upwards [(chartAt B a).open_target.mem_nhds
      ((chartAt B a).map_source (mem_chart_source B a))] with z hz
    exact congrArg (fun t => t - b.val) ((chartAt B a).right_inv hz)
  exact contMDiffAt_iff.mpr
    ⟨(continuous_subtype_val.sub continuous_const).continuousAt,h.contDiffWithinAt⟩

section Complete
variable [CompleteSpace B]

theorem translated_forward (i : κ) (y : T.base × X)
    (hy : y ∈ (T.totalChart i).source) :
    letI := T.totalCharts
    ContMDiffAt 𝓘(ℂ,B × ℂ) 𝓘(ℂ,B × ℂ) 1 ((T.atParameter b).E i) y := by
  let _ := T.totalCharts
  let j := M.pick y.2
  have hj : y ∈ (T.totalChart j).source := T.total_mem j y (M.pick_mem y.2)
  have h := T.total_transition j i y hj hy
  have ht : AnalyticAt ℂ (T.translation b)
      ((T.totalChart i ∘ (T.totalChart j).symm) (T.totalChart j y)) :=
    (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
  exact contMDiffAt_iff.mpr
    ⟨((T.atParameter b).E i).continuousAt hy,(ht.comp h).contDiffAt.contDiffWithinAt⟩

theorem translated_inverse (i : κ) (z : B × ℂ)
    (hz : z ∈ ((T.atParameter b).E i).target) :
    letI := T.totalCharts
    ContMDiffAt 𝓘(ℂ,B × ℂ) 𝓘(ℂ,B × ℂ) 1 ((T.atParameter b).E i).symm z := by
  let _ := T.totalCharts
  let y := ((T.atParameter b).E i).symm z
  let j := M.pick y.2
  have hi : y ∈ (T.totalChart i).source := ((T.atParameter b).E i).map_target hz
  have hj : y ∈ (T.totalChart j).source := T.total_mem j y (M.pick_mem y.2)
  have h := T.total_transition i j y hi hj
  have ht : AnalyticAt ℂ (T.translation b).symm z :=
    (analyticAt_fst.add analyticAt_const).prod analyticAt_snd
  have he : (T.translation b).symm z = T.totalChart i y :=
    (T.translation b).symm_apply_eq.mpr (((T.atParameter b).E i).right_inv hz).symm
  exact contMDiffAt_iff.mpr
    ⟨((T.atParameter b).E i).continuousAt_symm hz,
      (h.comp_of_eq ht he).contDiffAt.contDiffWithinAt⟩

end Complete

/-- Recenter the moving base at each parameter. The translated total
charts and their inverses are holomorphic in the moving atlas. -/
theorem regular_trial [FiniteDimensional ℂ B] :
    letI := T.totalCharts
    RegularTrial B (B × ℂ) T.projection b := by
  let _ := T.totalCharts
  let _ := FiniteDimensional.completeSpace ℂ B
  refine ⟨B,inferInstance,inferInstance,inferInstance,T.centered b,
    mem_chart_source B b,sub_self b.val,Eventually.of_forall (T.centered_holomorphic b),
    κ,T.middleOpen b,T.atParameter b,T.middle_open b,T.middle_cover b,rfl,rfl,?_⟩
  intro i x hx
  have hi : x.val ∈ (T.totalChart i).source := T.total_mem i _ hx
  have ht : (T.atParameter b).E i x.val ∈ ((T.atParameter b).E i).target :=
    ((T.atParameter b).E i).map_source hi
  exact ⟨((T.totalChart i).open_source.eventually_mem hi).mono (T.translated_forward b i),
    (((T.atParameter b).E i).open_target.eventually_mem ht).mono (T.translated_inverse b i)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover.Embeddings
end
