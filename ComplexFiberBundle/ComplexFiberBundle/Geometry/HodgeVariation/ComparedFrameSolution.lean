import ComplexFiberBundle.Geometry.HodgeVariation.MovingFrameSolution
import ComplexFiberBundle.Geometry.HodgeVariation.TransportMovingReduction
import ComplexFiberBundle.Geometry.HodgeVariation.OppositeHarmonicSolution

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

theorem flat_z_smooth (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (C.A i w + -higgsPart P i w)) z := by
  simp only [map_add,map_neg]
  exact (C.smooth i z hz l).add (((central P).property.2.1 i z hz l).neg)

theorem flat_bar_smooth (P : HiggsData J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (l : L →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (-adjointPart P i w)) z := by
  simp only [map_neg]
  exact ((barStar P (central P)).property.2.1 i z hz l).neg

def ComparedFrames : Prop :=
  ∃ E : ι → κ → X → L ≃ₗ[ℂ] L,
    (∀ i k x v w, E i k x ⁅v,w⁆ = ⁅E i k x v,E i k x w⁆) ∧
    (∀ i k a b x, x ∈ (j.e i).source → x ∈ (j'.e k).source →
      x ∈ (j.e a).source → x ∈ (j'.e b).source → ∀ v,
      E i k x (J'.g k b x v) = J.g i a x (E a b x v)) ∧
    (∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      ∀ (v : L) (l : L →ₗ[ℂ] ℂ),
      ContDiffAt ℝ ∞ (fun w => l (E i k ((j.e i).symm w) v)) z ∧
      ContDiffAt ℝ ∞ (fun w => l ((E i k ((j.e i).symm w)).symm v)) z) ∧
    ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      MixedRates C C' i k (fun w => j'.e k ((j.e i).symm w))
        (fun w => E i k ((j.e i).symm w)) z

open HiggsJets
variable [ConnectedSpace X]
    {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {n : ℕ} {g₀ : GroupFrame G L n}
    {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Qw : W → Principal g₀ j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}

/-- Compare the actual moving fields, using the negative flat
normalization and returning to the positive Higgs representative by
reflection of the transported metric. -/
theorem solution_of_compared_frames (F : Family M j)
    (c : ∀ w, HitchinConnection (Pw w) (Dw w)) (v : M × W)
    (a b : ι → ℂ → L) (h : admissible (F.m v.1) 1)
    (hσ : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k ((j.e i).symm w)) z)
    (hr : MovingRead P' (F.m v.1) a b)
    (heq : ComparedFrames (c v.2) C') :
    ReadsSolution F c (fun _ => a) (fun _ => b) v := by
  obtain ⟨E,hl,hg,he,hd⟩ := heq
  have hp : P'.reduction.pair = (oppositeData (Pw v.2)).reduction.pair :=
    LinearEquiv.ext fun x => LinearMap.ext fun y =>
      (C'.killing x y).trans (((c v.2).killing x y).symm)
  obtain ⟨K,hK⟩ := transport_moving_reduction _ (oppositeConnection (c v.2))
    P'.reduction hp E hσ he hl hg
  apply ReadsSolution.restore
  apply read_solution_of_frame F _ v h
  exact ⟨K,solves_of_mixed_rates (c v.2) C' _ _ _ hr K E hσ hl hK hd⟩

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
