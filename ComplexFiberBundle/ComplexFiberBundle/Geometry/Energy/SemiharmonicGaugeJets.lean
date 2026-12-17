import ComplexFiberBundle.Geometry.Energy.GaugeHiggsCurve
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

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace GaugeEnergy
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G L n} {Q : Principal g j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The three actual velocities of a family of configurations. -/
def Tangent (W : FamilyOfPairs P E) (v : E) (w : semiharmonicTriples P) : Prop :=
  Horizontal.Velocity W.fields v w ∧
  ∀ i z, z ∈ (j.e i).target →
    Rate (fun t : ℝ => (W.c (t • v)).val i z) (higgsFactor • w.val.2.1.val i z)

def linearPairs (w : semiharmonicTriples P) : FamilyOfPairs P ℝ where
  F := line (curvePart w)
  fields := linearFields w
  c t := (t:ℂ) • (higgsFactor • w.val.2.1)
  center := by simp
  smooth := by
    intro i z hz l
    simp only [Submodule.coe_smul,Pi.smul_apply,map_smul,smul_eq_mul]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (0,z) contDiffAt_fst).mul
      (contDiffAt_const.mul ((w.val.2.1.property.2.1 i z hz l).comp
        (f := fun p : ℝ × ℂ => p.2) (0,z) contDiffAt_snd))

theorem linearPairs_tangent (w : semiharmonicTriples P) :
    Tangent (linearPairs w) 1 w := by
  refine ⟨linear_velocity w,?_⟩
  intro i z _ l
  simp only [linearPairs,Submodule.coe_smul,Pi.smul_apply,map_smul,smul_eq_mul,mul_one]
  simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const
    (higgsFactor * l (w.val.2.1.val i z))

variable [CompactSpace X] [T2Space X] (C : HitchinConnection P D)

omit [CompactSpace X] [T2Space X] in
theorem all_jets (x : SemiharmonicTangent C) :
    ∃ (W : FamilyOfPairs P ℝ) (w : semiharmonicTriples P),
      tangentClass C w = x ∧ projection W 0 = (centralSolution C).val ∧ Tangent W 1 w ∧
      Linearized P (curvePart w) (higgsFactor • w.val.2.1) w.val.2.2 ∧
      FirstVariation w (velocity w) := by
  obtain ⟨w,rfl⟩ := tangentClass_surjective C x
  exact ⟨linearPairs w,w,rfl,projection_zero _,linearPairs_tangent w,linearized w,fixed_first w⟩

theorem gauge_germ (W : FamilyOfPairs P E) (M : Partition j) :
    (fun x => squaredNorm P (projection W x)) =ᶠ[𝓝 0] normValue W.fields M := by
  filter_upwards [config_around W] with x hx
  rw [projection,squaredNorm_point P M,hx.1,hx.2.2]
  rfl

end GaugeEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
