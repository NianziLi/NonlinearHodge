import NonlinearBKNMorphism.Geometry.Correspondence.SuspensionMorphism
import NonlinearBKNMorphism.Geometry.Correspondence.FormContinuity

/-!
# A centered holomorphic disk in the fiber

An affine change of coordinates sends the open unit ball into a chart
target about the prescribed point. Its inverse gives the reverse smooth
coordinate on the entire image of the disk chart.
-/

open scoped Manifold ContDiff Topology
namespace NonlinearBKNMorphism.Subexamples.MultiSection

/-- A centered chart with a specified compatible real scalar structure. -/
theorem fiber_disk_of_tower (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) 1 Y] (y : Y) :
    ∃ d : OpenPartialHomeomorph E Y, d 0 = y ∧ Metric.ball 0 1 ⊆ d.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d.symm d.target ∧
      ∀ z ∈ d.source, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) d z := by
  let _ := Graphs.realBaseSmooth E Y
  let c := chartAt E y
  have hy : y ∈ c.source := mem_chart_source _ _
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hy))
  let a : ℂ := r
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let e : E ≃ₜ E := {
    toFun := fun z => a • z + c y
    invFun := fun v => a⁻¹ • (v - c y)
    left_inv := fun z => by simp only [add_sub_cancel_right, inv_smul_smul₀ ha]
    right_inv := fun v => by simp only [smul_inv_smul₀ ha, sub_add_cancel]
    continuous_toFun := (continuous_const.smul continuous_id).add continuous_const
    continuous_invFun := continuous_const.smul (continuous_id.sub continuous_const) }
  have he : ContDiff ℂ ∞ e :=
    (contDiff_const.smul contDiff_id).add contDiff_const
  have hi : ContDiff ℂ ∞ e.symm :=
    contDiff_const.smul (contDiff_id.sub contDiff_const)
  let d := e.transOpenPartialHomeomorph c.symm
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · change c.symm (a • (0 : E) + c y) = y
    rw [smul_zero, zero_add, c.left_inv hy]
  · intro z hz
    change a • z + c y ∈ c.target
    apply hs
    have hn : ‖a‖ = r := by simp [a, abs_of_pos hr]
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, hn]
    exact mul_lt_of_lt_one_right hr (by simpa [Metric.mem_ball] using hz)
  · have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm c.target := contMDiffOn_chart_symm
    exact hc.comp (he.restrict_scalars ℝ).contMDiff.contMDiffOn (fun _ h => h)
  · have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c c.source := contMDiffOn_chart
    exact (hi.restrict_scalars ℝ).contMDiff.comp_contMDiffOn hc
  · intro z hz
    have hc : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) c.symm (e z) :=
      (mdifferentiable_chart (I := 𝓘(ℂ,E)) y).mdifferentiableAt_symm hz
    exact hc.comp z ((he.contMDiff z).mdifferentiableAt (by simp))

noncomputable section RestrictedScalars

local instance realScalars (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

local instance scalarTower (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E

/-- Every point of the fiber has a holomorphic disk chart containing
the unit ball in its domain. -/
theorem fiber_disk (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) 1 Y] (y : Y) :
    ∃ d : OpenPartialHomeomorph E Y, d 0 = y ∧ Metric.ball 0 1 ⊆ d.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d.symm d.target ∧
      ∀ z ∈ d.source, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) d z :=
  fiber_disk_of_tower E y

end RestrictedScalars

end NonlinearBKNMorphism.Subexamples.MultiSection
