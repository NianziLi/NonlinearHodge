import ComplexFiberBundle.Geometry.HodgeVariation.SignedHitchinMetric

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

/-- Compact conjugation as an affine map based at the Chern connection,
whose slots in holomorphic frames are (0,A). -/
def conjugateConn (c : HitchinConnection P D) (i : ι) (z : ℂ) (p : L × L) : L × L :=
  (-P.dag i z (p.2 - c.A i z), c.A i z - P.dag i z p.1)

theorem conjugate_involutive (c : HitchinConnection P D)
    (i : ι) (z : ℂ) (p : L × L) :
    conjugateConn c i z (conjugateConn c i z p) = p := by
  simp only [conjugateConn,sub_right_comm (c.A i z) _ (c.A i z),sub_self,zero_sub,
    map_neg,dag_square,neg_neg,sub_neg_eq_add,add_sub_cancel]

def sectionConnection (c : HitchinConnection P D) (r : ℝ) (i : ι) (z : ℂ) : L × L :=
  (addBar P r i z,c.A i z + addHol P r i z)

/-- The affine involution exchanges the signed families and inverts λ.
In particular it identifies the flat connections at λ=1. -/
theorem conjugate_section (c : HitchinConnection P D)
    (r : ℝ) (i : ι) (z : ℂ) :
    conjugateConn c i z (sectionConnection c r i z) =
      sectionConnection (oppositeConnection c) r⁻¹ i z := by
  simp only [conjugateConn,sectionConnection,add_sub_cancel_left,
    oppositeConnection,addBar,addHol,higgs_negative,
    map_smulₛₗ,map_neg,map_inv₀,conj_ofReal,ofReal_inv,inv_inv,neg_smul,
    adjointPart,dag_square,neg_neg,smul_neg,sub_neg_eq_add]
  rfl

def rawDerivative (P : HiggsData J) (u : V P) (i : ι) (z : ℂ) :=
  dH (R := reductionAtlas P) (Φ := P.H) u i z

/-- Sign in the fixed harmonic metric and the comparison derivatives
on the actual harmonic tangent used for the energy form. -/
theorem signed_comparison [T2Space X] [CompactSpace X] (c : HitchinConnection P D)
    (v w : V P) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    conjugateConn c i z (sectionConnection c 1 i z) =
      sectionConnection (oppositeConnection c) 1 i z ∧
    g (oppositeData P) (flipV P v) (flipV P w) = g P v w ∧
    rawDerivative P (A P v) i z = (-I) • rawDerivative P v i z ∧
    compact (reductionAtlas P) i z (rawDerivative P v i z) =
      rawDerivative (oppositeData P) (flipV P v) i z ∧
    rawDerivative (oppositeData P) (flipV P (A P v)) i z =
      I • rawDerivative (oppositeData P) (flipV P v) i z := by
  refine ⟨by simpa using conjugate_section c 1 i z,flipV_metric _ _,
    dH_rotate (R := reductionAtlas P) (Φ := P.H) v i z hz,
    derivative_sign (R := reductionAtlas P) (Φ := P.H) v i z hz,?_⟩
  have he (u : V P) : dSigmaH (R := reductionAtlas P) (Φ := P.H) u i z =
      rawDerivative (oppositeData P) (flipV P u) i z :=
    derivative_sign (R := reductionAtlas P) (Φ := P.H) u i z hz
  rw [← he,← he]
  exact dSigmaH_rotate (R := reductionAtlas P) (Φ := P.H) v i z hz

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end