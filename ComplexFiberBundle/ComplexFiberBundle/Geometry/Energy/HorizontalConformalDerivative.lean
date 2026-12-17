import ComplexFiberBundle.Geometry.Energy.NonlinearEnergyPullback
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

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Horizontal

def line (m : BeltramiRep j) : Family ℝ j where
  m t := scaleBeltrami (t:ℂ) m
  center := by intro i z _; simp [scaleBeltrami]
  smooth := by
    intro i z hz
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (0,z) contDiffAt_fst).mul
      ((m.smooth i z hz).comp (0,z) contDiffAt_snd)

theorem line_class (m : BeltramiRep j) : classOf (direction (line m) 1) = classOf m := by
  let Z : TangentField j := {
    v := fun _ _ => 0
    smooth := fun _ _ _ => contDiffAt_const
    law := fun _ _ _ _ _ => by simp }
  apply Quot.sound
  refine ⟨Z,fun i z hz => ?_⟩
  have h := speed_line (line m) 1 hz
  have ht : HasDerivAt (fun t : ℝ => (t:ℂ) * m.v i z) (m.v i z) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (m.v i z)
  simp only [line,scaleBeltrami,smul_eq_mul,mul_one] at h
  have he : m.v i z = (direction (line m) 1).v i z := ht.unique h
  rw [he]
  simp [exactRep,Z,delBar]

variable [Nonempty X] [CompactSpace X] [T2Space X] (C : HitchinConnection P D)

def conformal (C : HitchinConnection P D) : BaseTangent j →ₗ[ℝ] ℝ :=
  (infinitesimalEnergy C).comp (LinearMap.inl ℝ _ _)

/-- The real covector on the base is determined by the Dirichlet
energies in open conformal parameter neighborhoods. -/
theorem unique_conformal :
    ∃! d : BaseTangent j →ₗ[ℝ] ℝ,
      ∀ (M : Partition j) (F : Family ℝ j),
        HasDerivAt (envelope F C M) (d (baseEquiv j (classOf (direction F 1)))) 0 := by
  have h (M : Partition j) (F : Family ℝ j) :
      HasDerivAt (envelope F C M) (conformal C (baseEquiv j (classOf (direction F 1)))) 0 := by
    obtain ⟨d,hd,he⟩ := Parametric.differential F C
    exact (hd M).hasDerivAt.congr_deriv (he 1)
  refine ⟨conformal C,h,?_⟩
  intro d hd
  obtain ⟨M⟩ := partition_exists j
  apply LinearMap.ext
  intro ξ
  obtain ⟨q,rfl⟩ := (baseEquiv j).surjective ξ
  refine Quot.inductionOn q ?_
  intro m
  have he := (hd M (line m)).unique (h M (line m))
  rw [line_class] at he
  exact he

end Horizontal

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
