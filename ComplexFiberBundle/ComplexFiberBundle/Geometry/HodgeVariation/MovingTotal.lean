import ComplexFiberBundle.Geometry.HodgeVariation.MovingCoordinates

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
open SurfaceMarking SurfaceMarking.MarkedSeparation SurfaceMarking.MarkedPoints
open SurfaceMarking.MarkedGluing SurfaceMarking.MarkedAtlas

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {ι κ : Type} {D : CurveDisks X ι} {M : Cover D B κ} {S : Type*} [TopologicalSpace S]

set_option maxHeartbeats 2400000

namespace Embeddings
variable (T : M.Embeddings)

def parameterInclusion : OpenPartialHomeomorph (T.base × X) (B × X) :=
  (chartAt B T.origin).prod (OpenPartialHomeomorph.refl X)

def totalChart (i : κ) : OpenPartialHomeomorph (T.base × X) (B × ℂ) :=
  T.parameterInclusion.trans (T.chart i)

theorem total_mem (i : κ) (q : T.base × X) (hq : q.2 ∈ M.U i) :
    q ∈ (T.totalChart i).source :=
  ⟨⟨⟨trivial,trivial⟩,trivial⟩,T.mem_chart i q.1 hq⟩

theorem total_mem_iff (i : κ) (q : T.base × X) :
    q ∈ (T.totalChart i).source ↔ q.2 ∈ M.U i := by
  refine ⟨fun h => ?_,T.total_mem i q⟩
  have hh : (q.1.val,q.2) ∈ (T.chart i).source := h.2
  rw [T.source_eq] at hh
  exact hh.2

theorem total_fst (i : κ) (q : T.base × X) :
    (T.totalChart i q).1 = q.1.val :=
  T.chart_fst i (q.1.val,q.2)

theorem total_cancel (i : κ) {z : B × ℂ} (hz : z ∈ (T.totalChart i).target) :
    T.parameterInclusion ((T.totalChart i).symm z) = (T.chart i).symm z :=
  T.parameterInclusion.right_inv hz.2

/-- The complex structure on the product given by the moving coordinates. -/
abbrev totalCharts : ChartedSpace (B × ℂ) (T.base × X) where
  atlas := range T.totalChart
  chartAt := fun q => T.totalChart (M.pick q.2)
  mem_chart_source := fun q => T.total_mem _ q (M.pick_mem _)
  chart_mem_atlas := fun _ => ⟨_,rfl⟩

theorem total_transition [CompleteSpace B] (i j : κ) (q : T.base × X)
    (hi : q ∈ (T.totalChart i).source) (hj : q ∈ (T.totalChart j).source) :
    AnalyticAt ℂ (T.totalChart j ∘ (T.totalChart i).symm) (T.totalChart i q) := by
  have h := T.analytic_transition i j q.1.property ((T.total_mem_iff i q).mp hi)
    ((T.total_mem_iff j q).mp hj)
  apply h.congr
  filter_upwards [(T.totalChart i).open_target.mem_nhds ((T.totalChart i).map_source hi)]
    with z hz
  exact congrArg (T.chart j) (T.total_cancel i hz).symm

theorem total_manifold [CompleteSpace B] :
    letI := T.totalCharts
    IsManifold 𝓘(ℂ,B × ℂ) 1 (T.base × X) := by
  let _ := T.totalCharts
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ z hz
  have hi : z ∈ (T.totalChart i).target := hz.1.1
  have hj : (T.totalChart i).symm z ∈ (T.totalChart j).source := hz.1.2
  have ha := T.total_transition i j _ ((T.totalChart i).map_target hi) hj
  rw [(T.totalChart i).right_inv hi] at ha
  exact ha.contDiffAt.contDiffWithinAt

theorem projection_holomorphic :
    letI := T.totalCharts
    ContMDiff 𝓘(ℂ,B × ℂ) 𝓘(ℂ,B) 1 T.projection := by
  let _ := T.totalCharts
  intro q
  let i := M.pick q.2
  have h : ContDiffAt ℂ 1 (fun z => ((T.totalChart i).symm z).1.val) (T.totalChart i q) := by
    apply contDiffAt_fst.congr_of_eventuallyEq
    have hq := T.total_mem i q (M.pick_mem q.2)
    filter_upwards [(T.totalChart i).open_target.mem_nhds ((T.totalChart i).map_source hq)]
      with z hz
    exact (T.total_fst i ((T.totalChart i).symm z)).symm.trans
      (congrArg Prod.fst ((T.totalChart i).right_inv hz))
  exact contMDiffAt_iff.mpr ⟨continuousAt_fst,h.contDiffWithinAt⟩

end Embeddings
end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.DiskMotion.Cover
end
