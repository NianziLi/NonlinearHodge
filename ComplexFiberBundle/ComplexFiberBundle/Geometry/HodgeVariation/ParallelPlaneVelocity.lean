import ComplexFiberBundle.Geometry.HodgeVariation.ParallelReadings
import ComplexFiberBundle.Geometry.HodgeVariation.InverseFrameVelocity

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open Complex LieAlgebra
open private directional_values from ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {z : ℂ}

theorem scalar_plane_of_parts {f : ℂ → ℂ} {a b : ℂ}
    (hu : ScalarBar (fun w => conj (f w)) z (conj a)) (hv : ScalarBar f z b) :
    HasFDerivAt f (planeDerivative a b) z := by
  have hd : DifferentiableAt ℝ f z := hv.choose_spec.1.differentiableAt
  obtain ⟨h₁,h₂⟩ := directional_values hv hu
  have he : fderiv ℝ f z = planeDerivative a b := by
    apply ContinuousLinearMap.ext
    intro v
    calc
      _ = fderiv ℝ f z (v.re • (1:ℂ) + v.im • I) := by simp [Complex.real_smul]
      _ = _ := by
        rw [map_add,map_smul,map_smul,h₁,h₂,planeDerivative_apply,Complex.real_smul,Complex.real_smul]
        conv_rhs =>
          rw [← Complex.re_add_im v]
        simp only [map_add,map_mul,conj_ofReal,conj_I]
        ring
  rw [← he]
  exact hd.hasFDerivAt

omit [FiniteDimensional ℂ L] in
theorem plane_of_dz_bar {f : ℂ → L} {a b : L} (hu : DzAt f z a) (hv : DbarAt f z b) :
    PlaneParts f z a b :=
  fun l => scalar_plane_of_parts (hu l) (hv l)

omit [FiniteDimensional ℂ L] in
theorem PlaneParts.pull {f : ℂ → L} {a b : L} {ζ : ℂ → ℂ} {r s : ℂ}
    (hf : PlaneParts f (ζ z) a b)
    (hu : ScalarBar (fun w => conj (ζ w)) z (conj r)) (hv : ScalarBar ζ z s) :
    PlaneParts (fun w => f (ζ w)) z (r • a + conj s • b) (s • a + conj r • b) := by
  intro l
  have h := (hf l).comp z (scalar_plane_of_parts hu hv)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply,planeDerivative_apply,map_add,map_mul,
    starRingEnd_self_apply,map_smul,smul_eq_mul]
  ring

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
