import ComplexFiberBundle.Geometry.HodgeVariation.ReadHarmonicSolution
import ComplexFiberBundle.Geometry.HodgeVariation.SignedHitchinMetric

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open Dirichlet.Evolution

open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
variable {κ : Type*} {j' : CurveAtlas X κ}
    {J' : AdjointFrames j' L} {P' : HiggsData J'} {D' : PrincipalJet J'}
    (C : HitchinConnection P D) (C' : HitchinConnection P' D')
    (K : Choices (oppositeData P)) {i : ι} {k : κ}
    {ζ : ℂ → ℂ} {E : ℂ → L ≃ₗ[ℂ] L} {z α β : ℂ}

/-- Compare the two flat connections in any pair of charts. The
connection forms contain the negative Higgs field on both sides. -/
def MixedRates (i : ι) (k : κ) (ζ : ℂ → ℂ) (E : ℂ → L ≃ₗ[ℂ] L) (z : ℂ) : Prop :=
  ∀ α β : ℂ, ScalarBar (fun w => conj (ζ w)) z (conj α) → ScalarBar ζ z β → ∀ v,
    DzAt (fun w => E w v) z
      (E z ⁅α • (C'.A k (ζ z) + -higgsPart P' k (ζ z)) +
        conj β • (-adjointPart P' k (ζ z)),v⁆ -
        ⁅C.A i z + -higgsPart P i z,E z v⁆) ∧
    DbarAt (fun w => E w v) z
      (E z ⁅β • (C'.A k (ζ z) + -higgsPart P' k (ζ z)) +
        conj α • (-adjointPart P' k (ζ z)),v⁆ -
        ⁅-adjointPart P i z,E z v⁆)

omit [FiniteDimensional ℂ L] in
private theorem rate_z (a μ : ℂ) (v : L ≃ₛₗ[starRingEnd ℂ] L) (u r : L) :
    a • (u + -r) + conj (μ * a) • (-v r) =
    a • u + (a • (-r) + conj μ • v (a • (-r))) := by
  simp only [smul_add,map_mul,map_smulₛₗ,map_neg,mul_smul,add_assoc]

omit [FiniteDimensional ℂ L] in
private theorem rate_bar (a μ : ℂ) (v : L ≃ₛₗ[starRingEnd ℂ] L)
    (hv : ∀ x, v (v x) = x) (u r : L) :
    (μ * a) • (u + -r) + conj a • (-v r) =
    (μ * a) • u + v (a • (-r) + conj μ • v (a • (-r))) := by
  simp only [smul_add,map_add,map_smulₛₗ,map_neg,conj_conj,hv,mul_smul,smul_neg]
  abel

theorem frame_of_rates {a μ : ℂ → ℂ}
    (h : MixedRates C C' i k ζ E z)
    (hl : ∀ x y, E z ⁅x,y⁆ = ⁅E z x,E z y⁆)
    (ht : ∀ x, (alter (oppositeData P) K).dag i z (E z x) = E z (P'.dag k (ζ z) x))
    (hb : ScalarBar ζ z (μ z * a z))
    (ha : ScalarBar (fun w => conj (ζ w)) z (conj (a z)))
    (hm : ∀ x, DbarAt (fun w => P'.dag k (ζ w) x) z
      (P'.dag k (ζ z) ⁅a z • C'.A k (ζ z),x⁆ - ⁅(μ z * a z) • C'.A k (ζ z),P'.dag k (ζ z) x⁆)) :
    FrameEquation (oppositeConnection C) K i μ E (fun w x => P'.dag k (ζ w) x)
      (fun w => a w • (-higgsPart P' k (ζ w)))
      (fun w => a w • C'.A k (ζ w)) (fun w => (μ w * a w) • C'.A k (ζ w)) z := by
  refine ⟨hl,ht,?_,?_,hm⟩
  · intro x
    have h₁ := (h _ _ ha hb x).2
    rw [show adjointPart P' k (ζ z) = P'.dag k (ζ z) (higgsPart P' k (ζ z)) from rfl,rate_bar _ _ _ (dag_square P' k (ζ z)),← dagger_negative P] at h₁
    exact h₁
  · intro x
    have h₁ := (h _ _ ha hb x).1
    rw [show adjointPart P' k (ζ z) = P'.dag k (ζ z) (higgsPart P' k (ζ z)) from rfl,rate_z,← higgs_negative P] at h₁
    exact h₁

/-- Read the Higgs coefficient and its compact adjoint in a common
frame, in a chart holomorphic for the varying complex structure. -/
def MovingRead (P' : HiggsData J') (m : BeltramiRep j) (a b : ι → ℂ → L) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    ∃ k : κ, (j.e i).symm z ∈ (j'.e k).source ∧
    let ζ := fun w => j'.e k ((j.e i).symm w)
    let μ := fun w => higgsFactor * m.v i w
    ∃ r : ℂ → ℂ,
      (∀ᶠ w in 𝓝 z, ScalarBar ζ w (μ w * r w)) ∧
      (∀ᶠ w in 𝓝 z, ScalarBar (fun y => conj (ζ y)) w (conj (r w))) ∧
      ∃ R : L ≃ₗ[ℂ] L, (∀ x y, R ⁅x,y⁆ = ⁅R x,R y⁆) ∧
        a i z = R (r z • P'.H.a k (ζ z)) ∧
        b i z = R (P'.dag k (ζ z) (r z • P'.H.a k (ζ z)))


end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
