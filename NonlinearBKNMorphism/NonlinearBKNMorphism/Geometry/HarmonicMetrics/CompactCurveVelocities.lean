import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitCompactVelocity
import NonlinearBKNMorphism.Geometry.HarmonicMetrics.AnalyticMatrixGroup

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open NzLean.NonlinearHarmonicMetrics.Definition515
open ComplexFiberBundle.Algebra.LieGroups
open ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

/-- Velocities at zero of arbitrary curves in a compact subgroup are velocities
of globally smooth curves in the same subgroup. The real subspace is exhibited
as the set of real generators of one-parameter subgroups. -/
theorem velocitySubspace (G : ComplexManifold.{0}) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [IsTopologicalGroup G.carrier]
    (K : Subgroup G.carrier) (hK : IsCompact (K : Set G.carrier)) :
    ∃ L : Submodule ℝ G.model,
      (∀ v, v ∈ L ↔ subgroupVelocity G K v) ∧
      ∀ (γ : ℝ → G.carrier), γ 0 = 1 → ContinuousAt γ 0 → (∀ t, γ t ∈ K) →
        ∀ v, HasDerivAt (fun t => chartAt G.model (1 : G.carrier) (γ t)) v 0 → v ∈ L := by
  obtain ⟨c,hd,hol,di,ha⟩ := generalExponentialChart G.model G.carrier
  refine ⟨compactLie c K hK,fun v => ?_,?_⟩
  · rw [orbitVelocity_iff G K hK,← lie_eq_subgroupLie (G := G) c K hK hd hol ha]
    rfl
  intro γ h₀ hc hγ v hv
  let e := chartAt G.model (1 : G.carrier)
  have he : (1 : G.carrier) ∈ e.source := mem_chart_source _ _
  have de : HasFDerivAt (e ∘ c.exp) (ContinuousLinearMap.id ℝ G.model) 0 := by
    have d := (hol 0).hasMFDerivAt.2
    change HasFDerivWithinAt (chartAt G.model (c.exp 0) ∘ c.exp)
      (chartD G.model G.model c.exp 0) (range (id : G.model → G.model)) (0 : G.model) at d
    have hid : chartD G.model G.model c.exp 0 = ContinuousLinearMap.id ℂ G.model :=
      ContinuousLinearMap.ext hd
    rw [c.exp_zero,Set.range_id,hid] at d
    exact (d.hasFDerivAt univ_mem).restrictScalars ℝ
  have hlim : Tendsto γ (𝓝 0) (𝓝 1) := h₀ ▸ hc
  have ht : (1 : G.carrier) ∈ c.exp.target := by
    simpa only [c.exp_zero] using c.exp.map_source c.zero_mem
  have hz : c.exp.symm (γ 0) = 0 := by rw [h₀,← c.exp_zero,c.exp.left_inv c.zero_mem]
  let d := c.exp.symm ∘ e.symm
  have ds : DifferentiableAt ℂ d (e (γ 0)) := by
    rw [h₀]
    have h : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp.symm (e.symm (e 1)) := by
      rw [e.left_inv he]
      exact di.self_of_nhds
    exact mdifferentiableAt_iff_differentiableAt.mp (h.comp _
      ((mdifferentiable_chart (I := 𝓘(ℂ,G.model)) (1 : G.carrier)).mdifferentiableAt_symm
        (e.map_source he)))
  let w := fderiv ℝ d (e (γ 0)) v
  have dw : HasDerivAt (fun t : ℝ => c.exp.symm (γ t)) w 0 := by
    refine ((ds.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv).congr_of_eventuallyEq ?_
    filter_upwards [hlim.eventually (e.open_source.mem_nhds he)] with t h
    exact congrArg c.exp.symm (e.left_inv h).symm
  have dw' : HasDerivAt (fun t : ℝ => e (γ t)) w 0 := by
    have de' : HasFDerivAt (e ∘ c.exp) (ContinuousLinearMap.id ℝ G.model)
        (c.exp.symm (γ 0)) := by rw [hz]; exact de
    refine (de'.comp_hasDerivAt 0 dw).congr_of_eventuallyEq ?_
    filter_upwards [hlim.eventually (c.exp.open_target.mem_nhds ht)] with t h
    exact congrArg e (c.exp.right_inv h).symm
  rw [dw'.unique hv] at dw
  exact subgroupRightVelocity c K hK γ h₀ (hlim.mono_left nhdsWithin_le_nhds)
    hγ v dw.hasDerivWithinAt

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
end
