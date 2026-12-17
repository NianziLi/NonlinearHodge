import ComplexFiberBundle.Geometry.Energy.NonlinearDirichletDifferential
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

variable (F : Family E j) [Nonempty X] (C : HitchinConnection P D)

omit [Nonempty X] in
theorem center_small : admissible (F.m 0) 1 := by
  intro i z hz
  simp [F.center i z hz]

theorem center_harmonic :
    IsHarmonic C (F.m 0) 1 (center_small F) (origin P) := by
  have e (R : HiggsData J) (a : Hol J) :
      Harmonic.rotated R a (F.m 0) 1 (center_small F) =
      Harmonic.rotated R a (F.m 0) 0 (admissible_zero _) := by
    apply Subtype.ext
    funext i z
    by_cases hz : z ∈ (j.e i).target
    · rw [rotated_val _ _ _ _ _ i z hz,rotated_val _ _ _ _ _ i z hz]
      simp [F.center i z hz]
    · rw [(Harmonic.rotated R a _ _ (center_small F)).property.1 i z hz,
        (Harmonic.rotated R a (F.m 0) _ (admissible_zero _)).property.1 i z hz]
  unfold IsHarmonic
  rw [e]
  exact origin_harmonic C _

/-- The fixed connection and varying conformal structure together with
any smooth reduction satisfying the corresponding harmonic equation. -/
structure Point (F : Family E j) (C : HitchinConnection P D) where
  x : E
  small : admissible (F.m x) 1
  K : Choices P
  harmonic : IsHarmonic C (F.m x) 1 small K

def basePoint : Point F C := ⟨0,center_small F,origin P,center_harmonic F C⟩

def physical (M : Partition j) (s : Point F C) := value C M (F.m s.x) 1 s.K

theorem physical_eq [T2Space X] (M : Partition j) (s : Point F C) :
    physical F C M s = envelope F C M s.x :=
  equals_infimum C M s.harmonic

def locus : Set E := range (Point.x (F := F) (C := C))

theorem zero_mem : 0 ∈ locus F C := ⟨basePoint F C,rfl⟩

def selected (M : Partition j) (x : E) : ℝ := by
  classical
  exact if h : x ∈ locus F C then physical F C M h.choose else 0

theorem selected_eq [T2Space X] (M : Partition j) {x : E} (hx : x ∈ locus F C) :
    selected F C M x = envelope F C M x := by
  classical
  rw [selected,dite_eq_left hx,physical_eq]
  exact congrArg (envelope F C M) hx.choose_spec

theorem selected_physical [T2Space X] (M : Partition j) (s : Point F C) :
    selected F C M s.x = physical F C M s := by
  rw [physical_eq,selected_eq F C M ⟨s,rfl⟩]

end Parametric
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
