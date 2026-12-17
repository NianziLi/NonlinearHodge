import ComplexFiberBundle.Geometry.HodgeVariation.SignedRelativeComparison

noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}

variable {t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}

namespace ProductGerm

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)

def linearPart {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (F : U → V) (v : U) : V :=
  (Real.sqrt 2)⁻¹ • (F v - I • F (I • v))

/-- The normalized complex-linear part of the character differential. -/
def betaBack (k : ProductGerm H (flatProduct N L).product C a B b r)
    (v : Coord C.D.dim) : Coord B.D.dim :=
  linearPart (fun v => (k.E v).2.val) v

/-- The inverse differential evaluated at vertical velocities. -/
def betaForth (k : ProductGerm H (flatProduct N L).product C a B b r)
    (w : ↥(verticalTangent B s b)) : Coord C.D.dim :=
  linearPart (fun y : ↥(verticalTangent B s b) => k.E.symm (0,y)) w

variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {M₀ : HitchinConnection P D₀}

namespace JointReading
variable {k} (τ : JointReading k M₀)

variable [T2Space X₀] [CompactSpace X₀]
open ComplexFiberBundle.Geometry.Energy

variable (β : ↥(verticalTangent B s b) ≃ₗ[ℂ] LinearMap.ker τ.π)
    (hβ : ∀ u : V P, τ.harmonic (β (τ.coordinate u)) =
      (Real.sqrt 2)⁻¹ • (u + VerticalHarmonic.C P u))

include hβ in
theorem compatible_of_beta : τ.Compatible := by
  intro u
  have h : β (τ.coordinate (VerticalHarmonic.A P u)) =
      β (I • (τ.coordinate u : ↥(verticalTangent B s b))) := by
    apply τ.harmonic.injective
    erw [map_smul β,map_smul τ.harmonic,hβ,hβ]
    exact HitchinTwist.twist_intertwines _ _ (A_sq P) (B_sq P) (BA P) u
  exact congrArg Subtype.val (β.injective h)

include hβ in
theorem beta_forth (w : ↥(verticalTangent B s b)) :
    k.betaForth w = (β w).val := by
  obtain ⟨u,hu⟩ := τ.coordinate.surjective w
  have he : τ.coordinate (VerticalHarmonic.A P u) =
      (I • w : ↥(verticalTangent B s b)) := by
    apply Subtype.ext
    rw [τ.compatible_of_beta β hβ u,hu]
    rfl
  change (Real.sqrt 2)⁻¹ • ((τ.fiberVelocity.symm w).val -
    I • (τ.fiberVelocity.symm (I • w : ↥(verticalTangent B s b))).val) = _
  have h₁ : τ.fiberVelocity.symm w = τ.harmonic.symm u := by
    rw [← hu]
    exact τ.fiberVelocity.symm_apply_apply _
  have h₂ : τ.fiberVelocity.symm (I • w : ↥(verticalTangent B s b)) =
      τ.harmonic.symm (VerticalHarmonic.A P u) := by
    rw [← he]
    exact τ.fiberVelocity.symm_apply_apply _
  rw [h₁,h₂]
  have hz : (Real.sqrt 2)⁻¹ • (τ.harmonic.symm u -
      I • τ.harmonic.symm (VerticalHarmonic.A P u)) = β w := by
    apply τ.harmonic.injective
    erw [← hu,hβ,map_smul (τ.harmonic.restrictScalars ℝ)]
    change (Real.sqrt 2)⁻¹ • τ.harmonic (τ.harmonic.symm u -
      I • τ.harmonic.symm (VerticalHarmonic.A P u)) = _
    rw [map_sub,map_smul,τ.harmonic.apply_symm_apply,
      τ.harmonic.apply_symm_apply]
    change _ • (u - VerticalHarmonic.B P (VerticalHarmonic.A P u)) = _
    rw [BA,sub_neg_eq_add]
  exact congrArg Subtype.val hz

include hβ in
theorem beta_back (x : LinearMap.ker τ.π) :
    k.betaBack x.val = (β.symm x).val := by
  obtain ⟨u,rfl⟩ := τ.harmonic.symm.surjective x
  have he : β.symm (τ.harmonic.symm u) =
      τ.coordinate ((Real.sqrt 2)⁻¹ • (u - VerticalHarmonic.C P u)) := by
    apply β.injective
    rw [β.apply_symm_apply]
    apply τ.harmonic.injective
    rw [τ.harmonic.apply_symm_apply,hβ,map_smul,map_sub,C_sq,
      ← smul_add,smul_smul,← mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [sub_add_sub_cancel,sub_neg_eq_add,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he,← AB]
  have hB : VerticalHarmonic.B P u = I • u := rfl
  rw [hB,map_smul,map_sub]
  have hc := τ.compatible_of_beta β hβ (I • u)
  unfold betaBack linearPart
  rw [Submodule.coe_smul_of_tower,Submodule.coe_sub,hc]
  have eq : τ.coordinate (I • u) = τ.fiberVelocity (I • τ.harmonic.symm u) := by
    rw [← map_smul τ.harmonic.symm]
    rfl
  rw [eq]
  rfl

/-- A single pair of chart expressions determines the operator in
both directions. The same complex isometry occurs in the reciprocal
Gauss–Manin and Kodaira–Spencer identities. -/
def MarkedTwist : Prop :=
  ∃ β : ↥(verticalTangent B s b) ≃ₗ[ℂ] LinearMap.ker τ.π,
    (∀ w : ↥(verticalTangent B s b), k.betaForth w = (β w).val) ∧
    (∀ x : LinearMap.ker τ.π, k.betaBack x.val = (β.symm x).val) ∧
    (∀ u : V P, τ.harmonic (β (τ.coordinate u)) =
      (Real.sqrt 2)⁻¹ • (u + VerticalHarmonic.C P u)) ∧
    (∀ u v, g P (τ.harmonic (β (τ.coordinate u))) (τ.harmonic (β (τ.coordinate v))) =
      g P u v) ∧
    (∀ μ, τ.harmonic (τ.antiholomorphic μ) =
      I • VerticalHarmonic.A P (τ.harmonic (τ.ks μ))) ∧
    (∀ μ, τ.harmonic (τ.ks μ) =
      -(I • VerticalHarmonic.A P (τ.harmonic (τ.antiholomorphic μ)))) ∧
    ∀ (q : τ.Lift), τ.Orthogonal q → ∀ μ,
      τ.fiberVelocity (Splittings.difference q τ.gm μ) =
        (2 * radius P) • β.symm (τ.ks μ) ∧
      τ.ks μ = (2 * radius P)⁻¹ • β (τ.fiberVelocity (Splittings.difference q τ.gm μ))

theorem marked_twist (h : τ.TwistedComparison) : τ.MarkedTwist := by
  obtain ⟨_,β,hβ,ht⟩ := h
  exact ⟨β,τ.beta_forth β hβ,τ.beta_back β hβ,hβ,ht⟩

end JointReading
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
