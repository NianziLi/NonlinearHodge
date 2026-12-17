import ComplexFiberBundle.Geometry.HodgeVariation.ChernVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.RightVelocityCurves

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


open Complex
variable {G Z η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]


theorem centered_speed_of_curves (H : Charts G Z η) (e : η) (f : ℂ → G)
    (z : ℂ) (A B : Z)
    (h : ∀ γ : ℝ → ℂ, γ 0 = z → ∀ a : ℂ, HasDerivAt γ a 0 →
      ContinuousAt (f ∘ γ) 0 ∧
      HasDerivAt (fun t => H.c e (f (γ t) * (f z)⁻¹)) (-a • A - conj a • B) 0) :
    ContinuousAt f z ∧ DifferentiableAt ℝ (fun ξ => H.c e (f ξ * (f z)⁻¹)) z ∧
      ∀ a : ℂ, rightVelocity H e f z a = -(a • A + conj a • B) := by
  let U : ℂ →L[ℝ] Z := ((ContinuousLinearMap.id ℂ ℂ).smulRight A).restrictScalars ℝ
  let V : ℂ →L[ℝ] Z := ((ContinuousLinearMap.id ℂ ℂ).smulRight B).restrictScalars ℝ
  let W := -U - V.comp Complex.conjCLE.toContinuousLinearMap
  have hw (a : ℂ) : W a = -(a • A) - conj a • B := rfl
  have hd := right_velocity_of_curves H e f z W (by
    intro γ hγ a ha
    rw [hw,← neg_smul]
    exact h γ hγ a ha)
  refine ⟨hd.1,hd.2.differentiableAt,?_⟩
  intro a
  rw [rightVelocity,hd.2.fderiv,hw]
  abel

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
