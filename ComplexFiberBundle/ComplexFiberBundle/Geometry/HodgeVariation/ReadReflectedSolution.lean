import ComplexFiberBundle.Geometry.HodgeVariation.ActualHarmonicNorm
import ComplexFiberBundle.Geometry.HodgeVariation.ReflectedHarmonic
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
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open ProductVariation

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {n : ℕ} {g₀ : GroupFrame G L n}
    {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Qw : W → Principal g₀ j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}

variable {F : Family M j} {c : ∀ w, HitchinConnection (Pw w) (Dw w)}

open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog

variable {a b : M × W → ι → ℂ → L} {v : M × W}

omit [T2Space X] [CompactSpace X] [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem ReadsSolution.of_reflected
    (hr : ReadsSolution F (fun w => oppositeConnection (c w)) a b v)
    (href : ∀ K : Choices (oppositeData (Pw v.2)), ∃ T : Choices (Pw v.2),
      Reflects (Pw v.2) (alter (oppositeData (Pw v.2)) K) (alter (Pw v.2) T)) :
    ReadsSolution F c (-a) (-b) v := by
  obtain ⟨h,K,hK,he⟩ := hr
  obtain ⟨T,hT⟩ := href K
  refine ⟨h,T,hT.harmonic (c v.2) hK,?_⟩
  intro p i z hz
  obtain ⟨R,hR,ha,hb⟩ := he i z hz
  let P := Pw v.2
  let S := alter (oppositeData P) K
  refine ⟨(signFrame P S i z).trans R,fun u w => ?_,?_,?_⟩
  · change R (changeOp P S i z ⁅u,w⁆) =
      ⁅R (changeOp P S i z u),R (changeOp P S i z w)⁆
    rw [change_bracket P S i z hz,hR]
  · simp only [Pi.neg_apply,ha]
    exact (map_neg R _).symm.trans (congrArg R (hT.moving (c v.2) (beltrami F v.1)
      (beltrami_small F h) hz).1.symm)
  · simp only [Pi.neg_apply,hb]
    exact (map_neg R _).symm.trans (congrArg R (hT.moving (c v.2) (beltrami F v.1)
      (beltrami_small F h) hz).2.symm)

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [FiniteDimensional ℂ L] in
theorem RegularField.neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : V} {d : V → ι → ℂ → L} (hd : RegularField j u d) :
    RegularField j u (-d) := by
  intro i z hz l
  simpa only [Pi.neg_apply,map_neg] using (hd i z hz l).neg

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
