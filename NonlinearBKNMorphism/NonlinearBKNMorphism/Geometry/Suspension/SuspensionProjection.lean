import NonlinearBKNMorphism.Geometry.Suspension.SuspensionAtlas

/-! # The holomorphic projection of the suspension -/

open Set Filter Topology TopologicalSpace
open scoped Manifold
noncomputable section

namespace NonlinearHodge.PaperGeometry.Suspension

variable {S E Γ Y : Type*} [Group Γ] [MulAction Γ E] [MulAction Γ Y]
  [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace Γ] [DiscreteTopology Γ] [ContinuousConstSMul Γ Y] [Nonempty Y]
  (p : E → S) (preserve : ∀ g : Γ, ∀ e : E, p (g • e) = p e)
  (hp : Continuous p) (A : DeckAtlas p preserve)
  {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [ChartedSpace B S] [ChartedSpace V Y]

local notation "T" => Total Γ E Y
local notation "PModel" => ModelWithCorners.prod 𝓘(ℂ,B) 𝓘(ℂ,V)

theorem DeckAtlas.contMDiffAt_productChart (z : T) :
    letI : ChartedSpace (ModelProd B V) T := A.complexChartedSpace (Y := Y) p preserve hp
    ContMDiffAt PModel PModel ⊤ (A.productChart p preserve hp (project p preserve z)) z := by
  letI := A.productChartedSpace (Y := Y) p preserve hp
  letI : ChartedSpace (ModelProd B V) T := ChartedSpace.comp (ModelProd B V) (S × Y) T
  have hz := mem_chart_source (S × Y) z
  apply contMDiffAt_iff.mpr
  refine ⟨(chartAt (S × Y) z).continuousAt hz, ?_⟩
  apply contDiffWithinAt_id.congr_of_eventuallyEq_of_mem
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := PModel) z] with y hy
    exact writtenInExtChartAt_chartAt_comp (I := PModel) z hy
  · exact ⟨_,rfl⟩

/-- The suspension projection is holomorphic in the complex atlas and in
a quotient product chart its local expression is the first projection. -/
theorem DeckAtlas.contMDiff_project :
    letI : ChartedSpace (ModelProd B V) T := A.complexChartedSpace (Y := Y) p preserve hp
    ContMDiff PModel 𝓘(ℂ,B) ⊤ (project (Y := Y) p preserve) := by
  letI := A.productChartedSpace (Y := Y) p preserve hp
  letI : ChartedSpace (ModelProd B V) T := ChartedSpace.comp (ModelProd B V) (S × Y) T
  intro z
  let s := project p preserve z
  let e := trivialization (Y := Y) p preserve (A.chart s) hp (A.domain s).isOpen ⟨s,A.mem s⟩
  have h : ContMDiffAt PModel PModel ⊤ e z := A.contMDiffAt_productChart p preserve hp z
  apply (contMDiffAt_fst.comp z h).congr_of_eventuallyEq
  have hz : z ∈ e.source := e.mem_source.mpr (A.mem s)
  filter_upwards [e.open_source.mem_nhds hz] with x hx
  exact (e.proj_toFun x hx).symm

end NonlinearHodge.PaperGeometry.Suspension
