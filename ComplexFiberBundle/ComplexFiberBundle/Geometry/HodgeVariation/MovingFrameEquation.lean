import ComplexFiberBundle.Geometry.HodgeVariation.ActualHarmonicNorm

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

/-- Covariance of the two parts of a flat connection, together with
the metric identity in the frame on the moving curve. -/
structure FrameEquation (C : HitchinConnection P D) (K : Choices P) (i : ι)
    (μ : ℂ → ℂ) (E : ℂ → L ≃ₗ[ℂ] L) (τ : ℂ → L → L)
    (q B B' : ℂ → L) (z : ℂ) : Prop where
  lie : ∀ x y, E z ⁅x,y⁆ = ⁅E z x,E z y⁆
  adj : ∀ x, (alter P K).dag i z (E z x) = E z (τ z x)
  bar : ∀ x, DbarAt (fun w => E w x) z
    (E z ⁅B' z + τ z (q z + conj (μ z) • τ z (q z)),x⁆ -
      ⁅adjointPart P i z,E z x⁆)
  dz : ∀ x, DzAt (fun w => E w x) z
    (E z ⁅B z + (q z + conj (μ z) • τ z (q z)),x⁆ -
      ⁅C.A i z + higgsPart P i z,E z x⁆)
  metric : ∀ x, DbarAt (fun w => τ w x) z (τ z ⁅B z,x⁆ - ⁅B' z,τ z x⁆)

/-- Local equations for the moving Higgs form in the original complex
coordinate. Here q is the Higgs coefficient after multiplication by
the Higgs factor. No global smooth choice of the comparing frames is
required. -/
def SolvesInFrames (C : HitchinConnection P D) (K : Choices P) (m : BeltramiRep j)
    (a b : ι → ℂ → L) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    ∃ (E : ℂ → L ≃ₗ[ℂ] L) (τ : ℂ → L → L) (q B B' : ℂ → L),
    let μ := fun w => higgsFactor * m.v i w
    let v := fun w => q w - conj (μ w) • τ w (q w)
    (∀ᶠ w in 𝓝 z, FrameEquation C K i μ E τ q B B' w) ∧
    (∃ d, DbarAt v z d ∧ τ z (d + ⁅B' z,v z⁆) = -(d + ⁅B' z,v z⁆)) ∧
    ∃ R : L ≃ₗ[ℂ] L, (∀ x y, R ⁅x,y⁆ = ⁅R x,R y⁆) ∧
      a i z = R (higgsFactor⁻¹ • q z) ∧ b i z = R (τ z (higgsFactor⁻¹ • q z))

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
