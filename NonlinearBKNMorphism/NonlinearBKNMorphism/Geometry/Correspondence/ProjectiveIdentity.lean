import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Analytic continuation for local homogeneous equations

A change of local lift can multiply a scalar equation by a nonzero
factor. Only the zero sets of the local holomorphic equations need agree.
-/

namespace NonlinearBKNMorphism.ProjectiveMonodromy

open NonlinearHodge.PaperGeometry Filter Set
open scoped Topology

/-- A scalar equation which is locally equivalent to holomorphic vanishing
propagates from a neighborhood through a connected open set. -/
theorem cross_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (ho : IsOpen U) (hc : IsPreconnected U)
    {x : E} (hx : x ∈ U) (f : E → ℂ)
    (hl : ∀ z ∈ U, ∃ g : E → ℂ, (∀ᶠ y in 𝓝 z, DifferentiableAt ℂ g y) ∧
      ∀ᶠ y in 𝓝 z, (g y = 0 ↔ f y = 0))
    (hz : ∀ᶠ y in 𝓝 x, f y = 0) : ∀ z ∈ U, f z = 0 := by
  let A := U ∩ {z | ∀ᶠ y in 𝓝 z, f y = 0}
  have ha : IsOpen A := ho.inter isOpen_setOfPred_eventually_nhds
  have hcl : closure A ∩ U ⊆ A := by
    rintro z ⟨hza, hzu⟩
    refine ⟨hzu, ?_⟩
    obtain ⟨g, hd, he⟩ := hl z hzu
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hd.and he)
    obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.mp hza r hr
    have hwb : w ∈ Metric.ball z r := Metric.mem_ball.mpr ((dist_comm w z).trans_lt hdw)
    have hg : DifferentiableOn ℂ g (Metric.ball z r) :=
      fun _ hy => (hb hy).1.differentiableWithinAt
    have han := MultiComplexRegularity.differentiableOn_analyticOnNhd Metric.isOpen_ball hg
    have hgw : g =ᶠ[𝓝 w] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hwb, hw.2] with y hy hfy
      exact (hb hy).2.mpr hfy
    have hgb := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball z r).isPreconnected hwb hgw
    filter_upwards [Metric.ball_mem_nhds z hr] with y hy
    exact (hb hy).2.mp (hgb hy)
  have hsub : U ⊆ A := hc.subset_of_closure_inter_subset ha ⟨x, hx, hx, hz⟩ hcl
  intro z hzu
  exact (show ∀ᶠ y in 𝓝 z, f y = 0 from (hsub hzu).2).self_of_nhds

end NonlinearBKNMorphism.ProjectiveMonodromy
