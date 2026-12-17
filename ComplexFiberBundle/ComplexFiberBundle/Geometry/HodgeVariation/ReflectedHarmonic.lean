import ComplexFiberBundle.Geometry.HodgeVariation.ReflectedTransport
import ComplexFiberBundle.Geometry.Energy.PhysicalHiggsNorm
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

namespace Harmonic
open MetricJet

open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

open Parametric

/-- Relative change of frame as a complex Lie algebra automorphism. -/
def signFrame (P R : HiggsData J) (i : ι) (z : ℂ) : L ≃ₗ[ℂ] L :=
  { changeOp P R i z with
    invFun := changeOp R P i z
    left_inv := fun v => by
      change changeOp R P i z (changeOp P R i z v) = v
      simp only [change_apply,dag_square]
    right_inv := fun v => by
      change changeOp P R i z (changeOp R P i z v) = v
      simp only [change_apply,dag_square] }

variable [Nonempty X] (C : HitchinConnection P D)
    {K : Choices (oppositeData P)} {T : Choices P}
    (h : Reflects P (alter (oppositeData P) K) (alter P T))

include h

theorem Reflects.harmonic {m : BeltramiRep j} {t : ℝ} {ht : admissible m t}
    (hc : IsHarmonic (oppositeConnection C) m t ht K) :
    IsHarmonic C m t ht T := by
  have hsub (x y : L) : -x - -y = -(x-y) := by abel
  let _ := killing C
  have ha := component_spec (oppositeConnection C) K
  have hb := component_spec C T
  apply h.closed ha hb _ C hc
  intro i z hz
  obtain ⟨e₁,e₂⟩ := h.fields ha hb hz
  rw [rotated_val _ _ _ _ _ i z hz,rotated_val _ _ _ _ _ i z hz]
  simp only [realForm,splitCoeff,map_smul,map_sub,map_add,e₁,e₂,smul_neg,
    ← neg_add,hsub]

theorem Reflects.moving (b : BeltramiRep j) (hb : small b)
    {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) :
    let a := (Parametric.moving (alter (oppositeData P) K)
      (component (oppositeConnection C) K) b hb).val i z
    let d := (Parametric.moving (alter P T) (component C T) b hb).val i z
    let Q := changeOp P (alter (oppositeData P) K) i z
    Q d = -a ∧ Q ((alter P T).dag i z d) = -(alter (oppositeData P) K).dag i z a := by
  intro a d Q
  have hsub (x y : L) : -x - -y = -(x-y) := by abel
  let _ := killing C
  obtain ⟨e₁,e₂⟩ := h.fields (component_spec (oppositeConnection C) K)
    (component_spec C T) hz
  have e : Q d = -a := by
    simp only [Q,d,a,Parametric.moving,map_smul,map_sub,e₁,e₂,smul_neg,
      hsub]
  refine ⟨e,?_⟩
  rw [h.intertwine hz,e,map_neg]

end Harmonic
end Reduction
end Dirichlet
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
