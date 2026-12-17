import ComplexFiberBundle.Geometry.HodgeVariation.MovingEnergyNorm
import ComplexFiberBundle.Geometry.HodgeVariation.ZeroComparedIntegral
import ComplexFiberBundle.Geometry.HodgeVariation.PullHitchinConnection

noncomputable section
open Complex LieAlgebra Filter Set
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open BeltramiEnergy Dirichlet Dirichlet.Reduction Dirichlet.Reduction.Harmonic
open Dirichlet.Parametric ProductVariation HiggsJets

variable {X ι κ L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι} {j' : CurveAtlas X κ}
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {J' : AdjointFrames j' L}
  {P : HiggsData J} {P' : HiggsData J'} {D : PrincipalJet J} {D' : PrincipalJet J'}

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]
    {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}
    {P₀ : HiggsData Q.adjoint} {D₀ : PrincipalJet Q.adjoint}
    {S δ : Type*} [TopologicalSpace S]
    {l : CurveAtlas S δ} {J₁ : AdjointFrames l L}
    {P₁ : HiggsData J₁} {D₁ : PrincipalJet J₁}

/-- The two atlases can be on distinct copies of the marked surface.
At the fixed curve the comparison of parallel frames suffices to
identify the harmonic norms, without equality of the reductions. -/
theorem fixed_norm_of_compared (α : X ≃ₜ S)
    (C : HitchinConnection P₀ D₀) (C₁ : HitchinConnection P₁ D₁)
    (N : Partition j) (N₁ : Partition l)
    (hd : ∀ i k z, z ∈ (j.e i).target → α ((j.e i).symm z) ∈ (l.e k).source →
      DifferentiableAt ℂ (fun w => l.e k (α ((j.e i).symm w))) z)
    (hσ : ∀ i k z, z ∈ (j.e i).target → α ((j.e i).symm z) ∈ (l.e k).source →
      ContDiffAt ℝ ∞ (fun w => l.e k (α ((j.e i).symm w))) z)
    (h : ComparedFrames C (pullConnection α C₁)) :
    fixedNorm N P₀ = fixedNorm N₁ P₁ := by
  let F := constantSurface j
  obtain ⟨a,b,hr⟩ := zero_moving_read (j:=j) (pullHiggs α P₁) hd
  have hr' : MovingRead (pullHiggs α P₁) (F.m 0) a b := hr
  rw [zero_compared_integral C (pullConnection α C₁) N hσ h hr]
  exact partition_integral_transfer_real N N₁ α _
    (Dirichlet.density P₁ (central P₁) (zeroBase l) 0)
    (moving_density_continuous F 0 (center_small F) hσ hr')
    (density_cont P₁ _ (admissible_zero (zeroBase l))) hσ
    (moving_density_transport F 0 (center_small F) hσ hr')

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
