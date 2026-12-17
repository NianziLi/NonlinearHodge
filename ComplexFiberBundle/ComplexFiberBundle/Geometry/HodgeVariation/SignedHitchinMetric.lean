import ComplexFiberBundle.Geometry.HodgeVariation.SignedComparisonPath
import ComplexFiberBundle.Geometry.HodgeVariation.HitchinReesFlat
import ComplexFiberBundle.Geometry.Energy.VerticalHermitianMetric

noncomputable section
open Complex LieAlgebra Filter
open scoped Manifold ContDiff Topology ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.RawHodgeComparison

set_option maxHeartbeats 2400000
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}

def oppositeData (P : HiggsData J) : HiggsData J :=
  ⟨opposite P.H,P.reduction⟩

omit [FiniteDimensional ℂ L] in
theorem higgs_negative (P : HiggsData J) (i : ι) (z : ℂ) :
    higgsPart (oppositeData P) i z = -higgsPart P i z := smul_neg _ _

theorem dagger_negative (P : HiggsData J) (i : ι) (z : ℂ) :
    adjointPart (oppositeData P) i z = -adjointPart P i z := by
  unfold adjointPart
  rw [higgs_negative,map_neg]
  rfl

/-- The sign change preserves the particular Hitchin solution,
including its Chern connection and compact reduction. -/
def oppositeConnection (c : HitchinConnection P D) : HitchinConnection (oppositeData P) D where
  killing := c.killing
  A := c.A
  off := c.off
  smooth := c.smooth
  glue := c.glue
  metric := c.metric
  holomorphic i z hz := by
    have h := (c.holomorphic i z hz).scale (-1)
    simp only [smul_zero,neg_one_smul] at h
    rw [show higgsPart (oppositeData P) i = fun w => -higgsPart P i w
      from funext (higgs_negative P i)]
    exact h
  curvature i z hz := by
    rw [higgs_negative,dagger_negative,neg_lie,lie_neg,neg_neg]
    exact c.curvature i z hz

def flipV (P : HiggsData J) : V P →ₗ[ℂ] V (oppositeData P) where
  toFun v := flip (R := reductionAtlas P) (Φ := P.H) v
  map_add' v w := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i z
      exact smul_add (-1 : ℂ) _ _
  map_smul' a v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i z
      exact smul_comm (-1:ℂ) a _

theorem flipV_eq (v : V P) (i : ι) (z : ℂ) :
    (flipV P v).val.1 i z = v.val.1 i z ∧ (flipV P v).val.2 i z = -v.val.2 i z :=
  ⟨rfl,neg_one_smul ℂ _⟩

theorem flipV_bijective (P : HiggsData J) : Function.Bijective (flipV P) := by
  constructor
  · intro v w eq
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun p => p.val.1) eq
    · funext i z
      apply neg_injective
      rw [← (flipV_eq v i z).2,← (flipV_eq w i z).2,eq]
  · intro v
    let u := flipV (oppositeData P) v
    have hu : u.val ∈ space P := by
      have eq : oppositeData (oppositeData P) = P := by
        unfold oppositeData opposite
        simp
      exact Eq.mp (congrArg (fun T => u.val ∈ space T) eq) u.property
    refine ⟨⟨u.val,hu⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i z
      rw [(flipV_eq _ i z).2]
      exact (congrArg Neg.neg (flipV_eq v i z).2).trans (neg_neg _)

theorem flipV_metric [T2Space X] [CompactSpace X] (v w : V P) :
    g (oppositeData P) (flipV P v) (flipV P w) = g P v w := by
  have he : coefficient (oppositeData P) (flipV P v) (flipV P w) = coefficient P v w := by
    funext i z
    unfold coefficient
    rw [(flipV_eq v i z).1,(flipV_eq w i z).1,(flipV_eq v i z).2,(flipV_eq w i z).2,
      map_neg,map_neg,LinearMap.neg_apply,map_neg,neg_neg]
    rfl
  rw [g_herm,g_herm,herm,herm,he]

theorem flipV_rotation (v : V P) :
    flipV P (A P v) = -(A (oppositeData P) (flipV P v)) := by
  apply Subtype.ext
  apply Prod.ext
  · funext i z
    rw [(flipV_eq _ i z).1,(A_apply _ _ i z).1,Submodule.coe_neg]
    change _ = -(A (oppositeData P) (flipV P v)).val.1 i z
    rw [(A_apply _ _ i z).1,(flipV_eq _ i z).2,map_neg,smul_neg,neg_neg]
    rfl
  · funext i z
    rw [(flipV_eq _ i z).2,(A_apply _ _ i z).2,Submodule.coe_neg]
    change _ = -(A (oppositeData P) (flipV P v)).val.2 i z
    rw [(A_apply _ _ i z).2,(flipV_eq _ i z).1]
    rfl

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end