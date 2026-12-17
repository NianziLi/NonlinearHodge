import ComplexFiberBundle.Geometry.HodgeVariation.MovingChernMetric
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex LieAlgebra Filter
open scoped ContDiff ComplexConjugate Topology
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

omit [FiniteDimensional ℂ L] in
private theorem conjugate_cancellation (τ : L ≃ₛₗ[starRingEnd ℂ] L)
    (hτ : ∀ v, τ (τ v) = v) (A x d : L) (a b r : ℂ) :
    let u := a • x - conj b • τ x
    let v := r • x + a • (b • d + conj a • (0:L)) -
      (conj r • τ x + conj b • (b • (-⁅A,τ x⁆) + conj a • τ (d + ⁅A,x⁆)))
    τ (v + ⁅b • A,u⁆) = -(v + ⁅b • A,u⁆) := by
  intro u v
  let t := r • x + a • (b • (d + ⁅A,x⁆))
  have he : v + ⁅b • A,u⁆ = t - τ t := by
    unfold v u t
    simp only [map_add,map_smulₛₗ,smul_lie,lie_sub,lie_smul]
    module
  rw [he,map_sub,hτ,neg_sub]

/-- In the initial coordinate the covariant antiholomorphic derivative
of the difference of the two type components is anti-self-adjoint. -/
theorem moving_higgs (C : HitchinConnection P D) {i : ι} {ζ μ a : ℂ → ℂ} {z : ℂ}
    (hz : ζ z ∈ (j.e i).target) (hs : ContDiffAt ℝ ∞ ζ z)
    (hb : ∀ᶠ w in 𝓝 z, ScalarBar ζ w (μ w * a w))
    (ha : ∀ᶠ w in 𝓝 z, ScalarBar (fun y => conj (ζ y)) w (conj (a w))) :
    let q := fun w => a w • (-(higgsPart P i (ζ w)))
    let τ := fun w (x : L) => P.dag i (ζ w) x
    let v := fun w => q w - conj (μ w) • τ w (q w)
    ∃ d, DbarAt v z d ∧ τ z (d + ⁅(μ z * a z) • C.A i (ζ z),v z⁆) =
      -(d + ⁅(μ z * a z) • C.A i (ζ z),v z⁆) := by
  intro q τ v
  let f := fun w => -(higgsPart P i w)
  let b := fun w => μ w * a w
  have hv : v = fun w => a w • f (ζ w) - conj (b w) • P.dag i (ζ w) (f (ζ w)) := by
    funext w
    unfold v q τ f b
    rw [map_smulₛₗ,map_mul,mul_smul]
  obtain ⟨r,hd,hr⟩ := moving_mixed (b := b) hs hb ha
  obtain ⟨hf,d,h₁,h₂⟩ := negative_readout C hz
  have h₃ := moving_chain hb.self_of_nhds ha.self_of_nhds h₁ hf
  have h₄ := moving_chain hb.self_of_nhds ha.self_of_nhds (dual_ordinary C hz hf) h₂
  rw [hv]
  refine ⟨_,barMinus (barTimesVector hd h₃) (barTimesVector hr h₄),?_⟩
  exact conjugate_cancellation (P.dag i (ζ z)) (dag_square P i (ζ z))
    (C.A i (ζ z)) (f (ζ z)) d (a z) (b z) r

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
