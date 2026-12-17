import ComplexFiberBundle.Geometry.HodgeVariation.RealDirectGerms

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace ℂ X] [ChartedSpace ℂ Y]

/-- Regard an ordinary complex chart as a chart with real coordinates. -/
abbrev real (u : OpenPartialHomeomorph X ℂ) : OpenPartialHomeomorph X Plane :=
  u.transHomeomorph coords.toHomeomorph

omit [ChartedSpace ℂ X] in
theorem change_direct {u v : OpenPartialHomeomorph X ℂ} {x : X}
    (hu : x ∈ u.source) (hv : x ∈ v.source)
    (hf : AnalyticAt ℂ (v ∘ u.symm) (u x))
    (hg : AnalyticAt ℂ (u ∘ v.symm) (v x)) :
    DirectAt (real v ∘ (real u).symm) (real u x) := by
  change DirectAt (coords ∘ (v ∘ u.symm) ∘ coords.symm) (coords (u x))
  apply analytic_direct (v := u ∘ v.symm) hf
  · rw [Function.comp_apply,u.left_inv hu]
    exact hg
  · have hv' : u.symm (u x) ∈ v.source := by rw [u.left_inv hu]; exact hv
    filter_upwards [u.open_target.mem_nhds (u.map_source hu),
      u.continuousAt_symm (u.map_source hu) (v.open_source.mem_nhds hv')] with z hz hz'
    simp only [Function.comp_apply,v.left_inv hz',u.right_inv hz,id_eq]

abbrev smoothCharts (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    ChartedSpace Plane X where
  atlas := Set.range fun x : X => real (chartAt ℂ x)
  chartAt x := real (chartAt ℂ x)
  mem_chart_source := mem_chart_source ℂ
  chart_mem_atlas x := ⟨x,rfl⟩

/-- The real surface uses the ordered basis (1,i) in every holomorphic chart. -/
def orientation (a : ComplexAtlas X) :
    let _ := smoothCharts X
    SurfaceOrientation X := by
  let _ := smoothCharts X
  refine ⟨fun _ => 1,fun _ => Or.inl rfl,?_⟩
  intro x
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  refine ⟨hy,?_⟩
  rw [one_mul,one_mul]
  exact (change_direct (mem_chart_source ℂ y) hy
    (a y x y (mem_chart_source ℂ y) hy) (a x y y hy (mem_chart_source ℂ y))).area_pos

def expression (m : X ≃ₜ Y) (x : X) : OpenPartialHomeomorph Plane Plane :=
  ((real (chartAt ℂ x)).symm.transHomeomorph m).trans (real (chartAt ℂ (m x)))

theorem direct_of_expression (m : X ≃ₜ Y) (a : ComplexAtlas X)
    (hm : ∀ x, DirectAt (expression m x) (real (chartAt ℂ x) x)) :
    let _ := smoothCharts X
    DirectMark (orientation a) m := by
  let _ := smoothCharts X
  refine ⟨?_,?_,?_⟩
  · intro x
    refine contMDiffAt_iff.mpr ⟨m.continuous.continuousAt,?_⟩
    exact (coords.symm.contDiff.contDiffAt.comp _ (hm x).smooth).contDiffWithinAt
  · intro y
    obtain ⟨x,rfl⟩ := m.surjective y
    refine contMDiffAt_iff.mpr ⟨m.symm.continuous.continuousAt,?_⟩
    rw [m.symm_apply_apply]
    let u := real (chartAt ℂ x)
    let v := real (chartAt ℂ (m x))
    have hu : x ∈ u.source := mem_chart_source ℂ x
    have hv : m x ∈ v.source := mem_chart_source ℂ (m x)
    have he : m (u.symm (u x)) = m x := congrArg m (u.left_inv hu)
    have hx : u x ∈ (expression m x).source :=
      ⟨u.map_source hu,show m (u.symm (u x)) ∈ v.source by rw [he]; exact hv⟩
    have hi := (hm x).inverse hx
    change ContDiffAt ℝ ∞ _ (v (m (u.symm (u x)))) at hi
    rw [he] at hi
    exact (hi.comp (chartAt ℂ (m x) (m x)) coords.contDiff.contDiffAt).contDiffWithinAt
  · intro p hp
    let u := chartAt Plane (p 0)
    let v := chartAt ℂ (m (p 0))
    let r := u ∘ p
    have hd : ContDiffAt ℝ ∞ r 0 := (contMDiffAt_iff_target.mp hp).2.contDiffAt
    have he : v ∘ m ∘ p =ᶠ[𝓝 0] coords.symm ∘ expression m (p 0) ∘ r := by
      filter_upwards [hp.continuousAt (u.open_source.mem_nhds (mem_chart_source Plane (p 0)))]
        with z hz
      change v (m (p z)) = v (m (u.symm (u (p z))))
      rw [u.left_inv hz]
    obtain ⟨L,dL,pL⟩ := (hm (p 0)).pos
    have dc := (coords.symm.hasFDerivAt.comp 0
      (dL.comp (f := r) 0 (hd.differentiableAt (by simp)).hasFDerivAt)).congr_of_eventuallyEq he
    change 0 < area (fderiv ℝ (v ∘ m ∘ p) 0 axisX) (fderiv ℝ (v ∘ m ∘ p) 0 axisY) ↔
      0 < 1 * signedArea (columns r 0)
    rw [dc.fderiv,one_mul]
    change 0 < signedArea (L (fderiv ℝ r 0 axisX),L (fderiv ℝ r 0 axisY)) ↔ _
    rw [area_image]
    exact mul_pos_iff_of_pos_left pL

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
