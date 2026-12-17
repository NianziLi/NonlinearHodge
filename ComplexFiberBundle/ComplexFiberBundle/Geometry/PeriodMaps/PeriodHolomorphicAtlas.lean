import ComplexFiberBundle.Geometry.PeriodMaps.PolarizedPeriodCharts

/-! Complex coordinate atlases and the locality of holomorphic maps. -/
noncomputable section
open Set Filter
open scoped Topology
namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- A complex atlas described before putting a topology on the space. -/
structure HAtlas (Y M J : Type*) [NormedAddCommGroup M] [NormedSpace ℂ M] where
  chart : J → PartialEquiv Y M
  cover : ∀ y, ∃ i, y ∈ (chart i).source
  overlap : ∀ i j, IsOpen ((chart i).symm.trans (chart j)).source
  hol : ∀ i j z, z ∈ (chart i).target → (chart i).symm z ∈ (chart j).source →
    DifferentiableAt ℂ (fun w => chart j ((chart i).symm w)) z

namespace HAtlas

variable {Y M J Z N K : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N]
    (A : HAtlas Y M J) (B : HAtlas Z N K)

def core : ChartedSpaceCore M Y where
  atlas := range A.chart
  chartAt y := A.chart (A.cover y).choose
  mem_chart_source y := (A.cover y).choose_spec
  chart_mem_atlas y := mem_range_self _
  open_source := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact A.overlap i j
  continuousOn_toFun := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ z hz
    exact (A.hol i j z hz.1 hz.2).continuousAt.continuousWithinAt

abbrev topology : TopologicalSpace Y := A.core.toTopologicalSpace

def op (i : J) : @OpenPartialHomeomorph Y M A.topology _ :=
  A.core.openPartialHomeomorph (A.chart i) (mem_range_self _)

theorem target_open (i : J) : IsOpen (A.chart i).target := by
  let : TopologicalSpace Y := A.topology
  exact (A.op i).open_target

theorem source_open (i : J) : IsOpen[A.topology] (A.chart i).source := by
  let : TopologicalSpace Y := A.topology
  exact (A.op i).open_source

abbrev chartedSpace : @ChartedSpace M _ Y A.topology := A.core.toChartedSpace

/-- Partial equivalences have arbitrary values away from their sources.
Local membership in the target chart is part of the coordinate criterion. -/
def Hol (f : Y → Z) : Prop :=
  ∀ i j z, z ∈ (A.chart i).target → f ((A.chart i).symm z) ∈ (B.chart j).source →
    (∀ᶠ w in 𝓝 z, f ((A.chart i).symm w) ∈ (B.chart j).source) ∧
    DifferentiableAt ℂ (fun w => B.chart j (f ((A.chart i).symm w))) z

variable {A B} in
theorem Hol.differentiableAt {f : Y → Z} (h : A.Hol B f) (i : J) (j : K) (z : M)
    (hz : z ∈ (A.chart i).target) (hj : f ((A.chart i).symm z) ∈ (B.chart j).source) :
    DifferentiableAt ℂ (fun w => B.chart j (f ((A.chart i).symm w))) z :=
  (h i j z hz hj).2

variable {A B} in
theorem Hol.continuous {f : Y → Z} (h : A.Hol B f) :
    @Continuous Y Z A.topology B.topology f := by
  let : TopologicalSpace Y := A.topology
  let : TopologicalSpace Z := B.topology
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨i,hi⟩ := A.cover y
  obtain ⟨j,hj⟩ := B.cover (f y)
  have ha : ContinuousAt (A.chart i) y := (A.op i).continuousAt hi
  have hy := (A.chart i).map_source hi
  have hb : f ((A.chart i).symm (A.chart i y)) ∈ (B.chart j).source := by
    rw [(A.chart i).left_inv hi]
    exact hj
  obtain ⟨hs,hd⟩ := h i j (A.chart i y) hy hb
  have hq : ContinuousAt (fun x => B.chart j (f x)) y := by
    apply (hd.continuousAt.comp ha).congr
    filter_upwards [(A.source_open i).mem_nhds hi] with x hx
    exact congrArg (fun t => B.chart j (f t)) ((A.chart i).left_inv hx)
  have hp : ContinuousAt (B.chart j).symm (B.chart j (f y)) :=
    (B.op j).continuousAt_symm ((B.chart j).map_source hj)
  apply (hp.comp (f := fun x => B.chart j (f x)) hq).congr
  filter_upwards [(A.source_open i).mem_nhds hi,ha.eventually hs] with x hx hs'
  rw [(A.chart i).left_inv hx] at hs'
  exact (B.chart j).left_inv hs'

/-- Testing in one coordinate pair at each point suffices for every pair. -/
theorem hol_of_local (f : Y → Z)
    (h : ∀ y, ∃ i j, y ∈ (A.chart i).source ∧ f y ∈ (B.chart j).source ∧
      (∀ᶠ w in 𝓝 (A.chart i y), f ((A.chart i).symm w) ∈ (B.chart j).source) ∧
      DifferentiableAt ℂ (fun w => B.chart j (f ((A.chart i).symm w))) (A.chart i y)) :
    A.Hol B f := by
  intro i j z hz hj
  obtain ⟨a,b,ha,hb,hlocal,hd⟩ := h ((A.chart i).symm z)
  have hg := A.hol i a z hz ha
  have ht : ∀ᶠ w in 𝓝 z, (A.chart i).symm w ∈ (A.chart a).source :=
    ((A.overlap i a).eventually_mem (show z ∈ _ from ⟨hz,ha⟩)).mono fun _ hw => hw.2
  have hs : ∀ᶠ w in 𝓝 z, f ((A.chart i).symm w) ∈ (B.chart b).source := by
    filter_upwards [ht,hg.continuousAt.eventually hlocal] with w hw he
    rw [(A.chart a).left_inv hw] at he
    exact he
  let F := fun w => B.chart b (f ((A.chart i).symm w))
  have hF : DifferentiableAt ℂ F z := by
    apply (hd.comp z hg).congr_of_eventuallyEq
    filter_upwards [ht] with w hw
    simp only [F,Function.comp_apply,(A.chart a).left_inv hw]
  have hFb : F z ∈ (B.chart b).target := (B.chart b).map_source hb
  have hFj : (B.chart b).symm (F z) ∈ (B.chart j).source := by
    unfold F
    rw [(B.chart b).left_inv hb]
    exact hj
  constructor
  · have hh : ∀ᶠ v in 𝓝 (F z), (B.chart b).symm v ∈ (B.chart j).source :=
      ((B.overlap b j).eventually_mem (show F z ∈ _ from ⟨hFb,hFj⟩)).mono fun _ hw => hw.2
    filter_upwards [hs,hF.continuousAt.eventually hh] with w hw hv
    unfold F at hv
    rw [(B.chart b).left_inv hw] at hv
    exact hv
  apply ((B.hol b j (F z) hFb hFj).comp z hF).congr_of_eventuallyEq
  filter_upwards [hs] with w hw
  simp only [F,Function.comp_apply,(B.chart b).left_inv hw]

end HAtlas
end NzLean.VariationNonabelianHodgeStructure.PeriodCharts
end
