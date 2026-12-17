import ComplexFiberBundle.Geometry.Energy.MovingHiggsCoefficient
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

def beltrami (x : E) := scaleBeltrami (((1:ℝ):ℂ) * higgsFactor) (F.m x)

omit [Nonempty X] in
theorem beltrami_small {x : E} (h : admissible (F.m x) 1) : small (beltrami F x) :=
  fun i z hz => lt_of_le_of_lt (h i z hz) (by norm_num)

def field (s : Point F C) :=
  moving (alter P s.K) (component C s.K) (beltrami F s.x) (beltrami_small F s.small)

/-- The energy ‖Φ‖² in the actual moving Higgs coframe. -/
def higgsNorm (M : Partition j) (s : Point F C) :=
  chartEnergy (alter P s.K) M (field F C s) (beltrami F s.x)

theorem norm_physical (M : Partition j) (s : Point F C) :
    higgsNorm F C M s = physical F C M s := by
  obtain ⟨h,e⟩ := energy_chart (alter P s.K) (component C s.K) M (F.m s.x) 1 s.small
  exact e.symm

theorem norm_equation (M : Partition j) (s : Point F C) (a : Hol J)
    (h : ∀ i z, z ∈ (j.e i).target → ∀ v,
      realField (alter P s.K) a (beltrami F s.x) i z v =
      realForm (alter P s.K) (component C s.K) i z v) :
    chartEnergy (alter P s.K) M a (beltrami F s.x) = higgsNorm F C M s := by
  rw [norm_physical]
  apply M.congr_density
  intro i z hz
  rw [density_is_wedge _ _ _ (beltrami_small F s.small) i z hz,funext (h i z hz)]
  rfl

variable [T2Space X] [CompactSpace X]

theorem norm_independent (M N : Partition j) {s t : Point F C} (h : s.x = t.x) :
    higgsNorm F C M s = higgsNorm F C N t := by
  have e : higgsNorm F C M s = higgsNorm F C N s :=
    chartEnergy_independent _ M N _ _
  rw [e,norm_physical,norm_physical,physical_eq,physical_eq,h]

theorem envelope_independent (M N : Partition j) {x : E}
    (h : admissible (F.m x) 1) : envelope F C M x = envelope F C N x := by
  have hv : value C M (F.m x) 1 = value C N (F.m x) 1 := by
    funext K
    obtain ⟨h₁,e₁⟩ := energy_chart (alter P K) (component C K) M _ _ h
    obtain ⟨h₂,e₂⟩ := energy_chart (alter P K) (component C K) N _ _ h
    exact (e₁.trans (chartEnergy_independent _ M N _ _)).trans e₂.symm
  unfold envelope infimum
  rw [hv]

theorem physical_extension (M N : Partition j) (s : Point F C) :
    higgsNorm F C N s = envelope F C M s.x := by
  rw [norm_physical,physical_eq,envelope_independent F C N M s.small]

end Parametric
end Dirichlet

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
