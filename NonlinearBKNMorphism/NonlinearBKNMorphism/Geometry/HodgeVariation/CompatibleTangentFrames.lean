import NonlinearBKNMorphism.Geometry.HodgeVariation.TangentDiskSystem
import NonlinearBKNMorphism.Geometry.HodgeVariation.NoInfinitesimalAutomorphisms
import NonlinearBKNMorphism.Geometry.HodgeVariation.AnalyticMarkingRigidity

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix

open SurfaceMarking
set_option maxHeartbeats 2400000

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type} [Fintype ι]

section Coefficients

variable {X : Type*} [TopologicalSpace X]

def coef (a b : OpenPartialHomeomorph X ℂ) (x : X) :=
  deriv (a ∘ b.symm) (b x)

theorem coef_comp {a b c : OpenPartialHomeomorph X ℂ} {x : X}
    (hb : x ∈ b.source) (hc : x ∈ c.source)
    (h : AnalyticAt ℂ (a ∘ b.symm) (b x)) (k : AnalyticAt ℂ (b ∘ c.symm) (c x)) :
    coef a b x * coef b c x = coef a c x := by
  have he : (b ∘ c.symm) (c x) = b x := congrArg b (c.left_inv hc)
  have hd : DifferentiableAt ℂ (a ∘ b.symm) ((b ∘ c.symm) (c x)) := by
    rw [he]
    exact h.differentiableAt
  have ht : (a ∘ b.symm) ∘ (b ∘ c.symm) =ᶠ[𝓝 (c x)] a ∘ c.symm := by
    have ho : b.source ∈ 𝓝 (c.symm (c x)) := by
      rw [c.left_inv hc]
      exact b.open_source.mem_nhds hb
    filter_upwards [(c.continuousAt_symm (c.map_source hc)).preimage_mem_nhds ho] with z hz
    exact congrArg a (b.left_inv hz)
  have hh := ht.deriv_eq
  rw [deriv_comp (h := b ∘ c.symm) _ hd k.differentiableAt,he] at hh
  exact hh

theorem coef_id {a : OpenPartialHomeomorph X ℂ} {x : X} (ha : x ∈ a.source) :
    coef a a x = 1 := by
  have ht : a ∘ a.symm =ᶠ[𝓝 (a x)] id := by
    filter_upwards [a.open_target.mem_nhds (a.map_source ha)] with z hz
    exact a.right_inv hz
  exact ht.deriv_eq.trans (deriv_id _)

theorem analytic_trans {a b c : OpenPartialHomeomorph X ℂ} {x : X}
    (hb : x ∈ b.source) (hc : x ∈ c.source)
    (h : AnalyticAt ℂ (a ∘ b.symm) (b x)) (k : AnalyticAt ℂ (b ∘ c.symm) (c x)) :
    AnalyticAt ℂ (a ∘ c.symm) (c x) := by
  have he : (b ∘ c.symm) (c x) = b x := congrArg b (c.left_inv hc)
  rw [← he] at h
  apply (h.comp k).congr
  have ho : b.source ∈ 𝓝 (c.symm (c x)) := by
    rw [c.left_inv hc]
    exact b.open_source.mem_nhds hb
  filter_upwards [(c.continuousAt_symm (c.map_source hc)).preimage_mem_nhds ho] with z hz
  exact congrArg a (b.left_inv hz)

end Coefficients

namespace LargeCoordinate

variable (a : LargeCoordinate X)

theorem to_chart (h : ComplexAtlas X) {x j : X} (hx : x ∈ a.e.source)
    (hj : x ∈ (chartAt ℂ j).source) :
    AnalyticAt ℂ (chartAt ℂ j ∘ a.e.symm) (a.e x) :=
  analytic_trans (mem_chart_source ℂ x) hx
    (h x j x (mem_chart_source ℂ x) hj) (a.inverse x hx)

theorem from_chart (h : ComplexAtlas X) {x j : X} (hx : x ∈ a.e.source)
    (hj : x ∈ (chartAt ℂ j).source) :
    AnalyticAt ℂ (a.e ∘ (chartAt ℂ j).symm) (chartAt ℂ j x) :=
  analytic_trans (mem_chart_source ℂ x) hj
    (a.forward x hx) (h j x x hj (mem_chart_source ℂ x))

end LargeCoordinate

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
