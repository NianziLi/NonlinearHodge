import NonlinearBKNMorphism.Geometry.HodgeVariation.InteriorCauchyCorrection
import NonlinearBKNMorphism.Cohomology.Dolbeault.DolbeaultKernelCriterion
import NonlinearBKNMorphism.Geometry.PeriodMaps.DiskAlgebraEstimate

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix


open LocalDolbeault

theorem holomorphic_on_disk {u : C(↥Disk,ℂ)}
    (hu : DifferentiableOn ℂ (extend u) (ball 0 1)) : u ∈ diskSpace := by
  refine hu.congr ?_
  intro z hz
  have hv := ball_subset_closedBall hz
  classical
  change ((if h : z ∈ Disk then ContinuousMap.evalCLM ℂ (⟨z,h⟩ : ↥Disk)
    else (0 : C(↥Disk,ℂ) →L[ℂ] ℂ)) u) = extend u z
  rw [dite_eq_left hv]
  exact (extend_coe u ⟨z,hv⟩).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A smooth linear patching A and the coefficients B of its
Dolbeault derivative. The boundedness conditions only use values,
not jets, of the input. -/
structure Patching (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  A : E →L[ℂ] C(↥Disk,ℂ)
  B : E →L[ℂ] C(↥Disk,ℂ)
  smooth : ∀ r z, ‖z‖ < 1 → DifferentiableAt ℝ (extend (A r)) z ∧
    ContDiffAt ℝ 1 (extend (B r)) z
  deriv : ∀ r z, ‖z‖ < 1 → dbar (extend (A r)) z 1 = extend (B r) z

namespace Patching

variable (P : Patching E)

def solution : E →L[ℂ] C(↥Disk,ℂ) := P.A - solver.comp P.B

theorem in_space (u : E) : P.solution u ∈ diskSpace := by
  apply holomorphic_on_disk
  intro z hz
  have h := (P.smooth u z (mem_ball_zero_iff.mp hz)).1
  have h₁ : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 (extend (P.B u)) w := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (P.smooth u w (mem_ball_zero_iff.mp hw)).2
  have h₂ := corrected h h₁ (P.deriv u z (mem_ball_zero_iff.mp hz))
  apply DifferentiableAt.differentiableWithinAt
  apply h₂.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  have hw' := ball_subset_closedBall hw
  rw [show extend (P.solution u) w = P.solution u ⟨w,hw'⟩ from extend_coe _ ⟨w,hw'⟩,
    show extend (P.A u) w = P.A u ⟨w,hw'⟩ from extend_coe _ ⟨w,hw'⟩]
  rfl

def project : E →L[ℂ] DiskAlgebra := P.solution.codRestrict diskSpace P.in_space

theorem project_eq (u : E) (v : DiskAlgebra) (ha : P.A u = v.val) (hb : P.B u = 0) :
    P.project u = v := by
  apply Subtype.ext
  change P.A u - solver (P.B u) = v.val
  rw [ha,hb,map_zero,sub_zero]

end Patching

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
