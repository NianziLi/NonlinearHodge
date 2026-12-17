import ComplexFiberBundle.Geometry.Energy.ReductionSymmetricPart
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

namespace Reduction
open Evolution
open ComplexFiberBundle.Geometry.HodgeVariation.CompactReductionLog
variable {R : HiggsData J}

/-- All compact reductions of the fixed adjoint frames, using the same
invariant Killing pairing as the central harmonic one. -/
abbrev Choices (P : HiggsData J) := {K : CompactReduction J // K.pair = P.reduction.pair}

def alter (P : HiggsData J) (K : Choices P) : HiggsData J := ⟨P.H,K.val⟩

def origin (P : HiggsData J) : Choices P := ⟨P.reduction,rfl⟩

variable [Nonempty X] (C : HitchinConnection P D)

def component (C : HitchinConnection P D) (K : Choices P) : Hol J :=
  (existence C (alter P K) K.property).exists.choose

theorem component_spec (K : Choices P) :
    SymmetricPart P (alter P K) (component C K) :=
  (existence C (alter P K) K.property).exists.choose_spec

theorem component_origin : component C (origin P) = central P :=
  (existence C (alter P (origin P)) rfl).unique (component_spec C _) (central_symmetric P)

/-- The actual integral at a given compact reduction. Only the conformal
structure is perturbed. The full connection is kept fixed. -/
def value (C : HitchinConnection P D) (M : Partition j)
    (m : BeltramiRep j) (t : ℝ) (K : Choices P) :=
  energy (alter P K) M m (component C K) t

theorem origin_value (M : Partition j) (m : BeltramiRep j) (t : ℝ) :
    value C M m t (origin P) = FixedEnergy.energy P M 0 m t := by
  rw [value,component_origin,← central_energy]
  rfl

theorem energy_representation (K : Choices P) :
    ∃ (s : Sec J) (hs : Hermitian P s), ∀ (M : Partition j) (m : BeltramiRep j) (t : ℝ),
      value C M m t K = energy P M m ((ray P s hs).q 1) t := by
  let _ := killing C
  obtain ⟨s,hs,hq⟩ := generator_exists P (alter P K) K.property
  have he := symmetric_unique (component_spec C K) (symmetric_transform s hs hq)
  refine ⟨s,hs,fun M m t => ?_⟩
  rw [value,he]
  exact transformed_energy s hs hq _ M m t

def infimum (C : HitchinConnection P D) (M : Partition j) (m : BeltramiRep j) (t : ℝ) :=
  sInf (range (value C M m t))

variable [T2Space X]

theorem compare (M : Partition j) {m : BeltramiRep j} {t : ℝ}
    (ht : admissible m t) (K : Choices P) :
    FixedEnergy.energy P M 0 m t - t^2 * M.integral (errorDensity P m) ≤ value C M m t K := by
  obtain ⟨s,hs,he⟩ := energy_representation C K
  rw [he,← central_energy]
  exact comparison C M ht (ray P s hs)

theorem minimum (M : Partition j) (m : BeltramiRep j) :
    IsMinOn (value C M m 0) univ (origin P) := by
  intro K _
  rw [origin_value]
  simpa using compare C M (admissible_zero m) K

theorem estimates (M : Partition j) {m : BeltramiRep j} {t : ℝ} (ht : admissible m t) :
    FixedEnergy.energy P M 0 m t - t^2 * M.integral (errorDensity P m) ≤ infimum C M m t ∧
      infimum C M m t ≤ FixedEnergy.energy P M 0 m t := by
  let _ : Nonempty (Choices P) := ⟨origin P⟩
  have h : FixedEnergy.energy P M 0 m t - t^2 * M.integral (errorDensity P m) ∈
      lowerBounds (range (value C M m t)) := by
    rintro _ ⟨K,rfl⟩
    exact compare C M ht K
  exact ⟨le_csInf (Set.range_nonempty _) h,
    csInf_le ⟨_,h⟩ (Set.mem_range.mpr ⟨origin P,origin_value C M m t⟩)⟩

theorem infimum_origin (M : Partition j) (m : BeltramiRep j) :
    infimum C M m 0 = FixedEnergy.energy P M 0 m 0 := by
  obtain ⟨h,k⟩ := estimates C M (admissible_zero m)
  exact le_antisymm k (by simpa using h)

end Reduction
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
