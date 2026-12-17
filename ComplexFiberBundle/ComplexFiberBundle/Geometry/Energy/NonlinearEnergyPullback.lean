import ComplexFiberBundle.Geometry.Energy.PhysicalHiggsNorm
import Mathlib.Analysis.SpecialFunctions.Exponential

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

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace Dirichlet
open BeltramiEnergy Set


namespace Parametric
open Reduction Reduction.Harmonic MetricJet
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (F : Family E j) [Nonempty X] [T2Space X] [CompactSpace X]
  (C : HitchinConnection P D)

/-- The same linear functional gives the differential of every
Dirichlet extension at the center and the derivative of the energy
restricted to the entire harmonic locus. On an open neighborhood,
the extension agrees with each harmonic Higgs norm wherever defined. -/
theorem nonlinearExtension :
    0 ∈ locus F C ∧
    (∀ᶠ x in 𝓝 (0 : E), admissible (F.m x) 1 ∧
      ∀ M N : Partition j, envelope F C M x = envelope F C N x) ∧
    (∀ (M N : Partition j) (s : Point F C),
      selected F C M s.x = higgsNorm F C N s ∧ higgsNorm F C N s = envelope F C M s.x) ∧
    ∃ d : E →L[ℝ] ℝ, (∀ M : Partition j, HasFDerivAt (envelope F C M) d 0 ∧
      HasFDerivWithinAt (selected F C M) d (locus F C) 0) ∧
      ∀ v, d v = infinitesimalEnergy C (baseEquiv j (classOf (direction F v)),0) := by
  refine ⟨zero_mem F C,?_,?_,physical_differential F C⟩
  · filter_upwards [uniform_small F] with x hx
    exact ⟨hx,fun M N => envelope_independent F C M N hx⟩
  · intro M N s
    rw [selected_eq F C M ⟨s,rfl⟩,physical_extension F C M N s]
    exact ⟨rfl,rfl⟩

variable {T Y H : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace H] {IY : ModelWithCorners ℝ T H} [TopologicalSpace Y]
  [ChartedSpace H Y]

/-- The differential of the actual Higgs norm on any manifold
parametrizing harmonic points. One can even change the partition
and the choice of harmonic reduction at each point. -/
theorem nonlinearEnergyPullback (W : Y → Point F C) (y : Y) (h : (W y).x = 0)
    (A : TangentSpace IY y →L[ℝ] E)
    (hA : HasMFDerivAt IY 𝓘(ℝ,E) (fun z => (W z).x) y A) :
    ∃ d : TangentSpace IY y →L[ℝ] ℝ,
      (∀ N : Y → Partition j,
        HasMFDerivAt IY 𝓘(ℝ,ℝ) (fun z => higgsNorm F C (N z) (W z)) y d) ∧
      ∀ v, d v = infinitesimalEnergy C (baseEquiv j (classOf (direction F (A v))),0) := by
  obtain ⟨d,hd,e⟩ := physical_pullback F C W y h A hA
  refine ⟨d,?_,e⟩
  obtain ⟨M⟩ := partition_exists j
  intro N
  have eq : (fun z => higgsNorm F C (N z) (W z)) = physical F C M ∘ W := by
    funext z
    rw [physical_extension F C M (N z),Function.comp_apply,physical_eq]
  rw [eq]
  exact hd M

end Parametric
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
