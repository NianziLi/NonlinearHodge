import ComplexFiberBundle.Geometry.HodgeVariation.MatrixFrameHolomorphic

noncomputable section
open Filter NonlinearHodge.PaperGeometry
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open ComplexFiberBundle.Geometry.HarmonicMetrics
open NonlinearHodge.PaperGeometry.LocalDolbeault
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Frobenius

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ}
local instance frameDerivativeTopology : TopologicalSpace (HMat n) :=
  (inferInstance : NormedAddCommGroup (HMat n)).toUniformSpace.toTopologicalSpace
local instance frameDerivativeModule : Module ℝ (HMat n) :=
  (inferInstance : NormedSpace ℝ (HMat n)).toModule
local instance frameDerivativeCModule : Module ℂ (HMat n) :=
  (inferInstance : NormedSpace ℂ (HMat n)).toModule
local instance frameDerivativeCharts : ChartedSpace (HMat n) (HMat n) := chartedSpaceSelf _


variable (G : ComplexManifold.{u}) [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]

/-- Translate the frame to the identity at the evaluation point before
differentiating a representation and its inverse. -/
theorem frame_representation_derivative (ρ : G.carrier →* HMat n)
    (σ : G.model →L[ℂ] HMat n)
    (hρ : ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) ∞ (fun g => ρ g))
    (hσ : HasMFDerivAt 𝓘(ℂ,G.model) 𝓘(ℂ,HMat n) (fun g => ρ g) (1 : G.carrier) σ)
    {r : ℂ → G.carrier} {z : ℂ} (hr : r z = 1) (hc : ContinuousAt r z)
    (hd : DifferentiableAt ℝ ((chartAt G.model (1 : G.carrier)) ∘ r) z) :
    DifferentiableAt ℝ (fun w => ρ (r w)) z ∧
    DifferentiableAt ℝ (fun w => ρ (r w)⁻¹) z ∧
    dbar (fun w => ρ (r w)) z 1 =
      σ (dbar ((chartAt G.model (1 : G.carrier)) ∘ r) z 1) := by
  let c := chartAt G.model (1 : G.carrier)
  have h0 : (c ∘ r) z = c 1 := by rw [Function.comp_apply,hr]
  have hF : HasFDerivAt (fun t => ρ (c.symm t)) σ ((c ∘ r) z) := by
    rw [h0]
    exact hσ.2.hasFDerivAt (by
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro t _
      exact ⟨t,rfl⟩)
  have hInv : DifferentiableAt ℂ (fun t => ρ (c.symm t)⁻¹) ((c ∘ r) z) := by
    rw [h0]
    have hc' : ContMDiffOn 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) ∞ c.symm c.target :=
      contMDiffOn_chart_symm
    have ht : c 1 ∈ c.target := c.map_source (mem_chart_source _ _)
    exact ((hρ _).comp (c 1) (hc'.contMDiffAt (c.open_target.mem_nhds ht)).inv).contDiffAt.differentiableAt (by simp)
  have hsrc : ∀ᶠ w in 𝓝 z, r w ∈ c.source :=
    hc (c.open_source.mem_nhds (by rw [hr]; exact mem_chart_source _ _))
  have he : (fun w => ρ (r w)) =ᶠ[𝓝 z] (fun t => ρ (c.symm t)) ∘ (c ∘ r) := by
    filter_upwards [hsrc] with w hw
    simp only [Function.comp_apply,c.left_inv hw]
  refine ⟨((hF.differentiableAt.restrictScalars ℝ).comp z hd).congr_of_eventuallyEq he,
    ((hInv.restrictScalars ℝ).comp z hd).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hsrc] with w hw
    simp only [Function.comp_apply,c.left_inv hw]
  rw [dbar_congr_germ he,dbar_holomorphic_comp hF.differentiableAt hd,hF.fderiv]

end ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal
end
