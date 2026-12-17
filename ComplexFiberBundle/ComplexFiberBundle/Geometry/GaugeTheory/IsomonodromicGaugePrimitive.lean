import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass

/-!
Li–Sheng, proof of Proposition 6.25. Extract a Hermitian primitive
from the vanishing of the marked deformation class. Both terms of
the Higgs differential are computed in the same representative.
-/
noncomputable section
open Complex LieAlgebra Filter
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
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D₀ : PrincipalJet J}


/-- The Green identity kills the residual part, even if the given
primitive of the full derivative is not Hermitian. -/
theorem hermitian_of_exact [T2Space X] [CompactSpace X]
    (w : semiharmonicTriples P) (he : (exactForms P).mkQ (velocity w) = 0) :
    ∃ ζ : Sec J, Hermitian P ζ ∧ HiggsPrimitive w ζ := by
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at he
  obtain ⟨u,hu⟩ := he
  have hz : Hermitian P 0 := fun i z => map_zero _
  have hzero : Shift w 0 (velocity w) := by
    intro i z hz
    constructor
    · change _ = _ + ⁅_,(0:L)⁆
      rw [lie_zero,add_zero]
    · rw [sub_self]
      change ChernAt P i (fun _ => (0:L)) z 0
      unfold ChernAt
      simp only [map_zero]
      exact DbarAt.zero z
  exact ⟨_,hermitian u 0 hz,realPrimitive w u 0 (velocity w) hz hzero hu⟩

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {D : Transport X G} {K : CompactForm V G}
  {C : HitchinConnection P D₀} (B : Frames V A D (ofHitchin C))
  {R : ReducedSurface V A D K}


/-- In (bar,z) order the equation for ζ is
D″ζ = (1/(2i)) (−ψ* + Φν/(2i), β*).
The joint tangent representative can differ from that used to compute
the product velocity, including by a change of marking. -/
theorem isomonodromicGaugePrimitive [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (ν : TeichTangent R.surface) (x : SemiharmonicTangent C)
    (w : semiharmonicTriples P)
    (hx : IsomonodromicLift B ν x) (hw : tangentClass C w = x) :
    ∃ ζ : Sec J, Hermitian P ζ ∧ HiggsPrimitive w ζ :=
  hermitian_of_exact w (semiharmonicLiftFlatClass B ν x w hx hw _ (fixed_first w))

end ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
end
