import ComplexFiberBundle.Geometry.HodgeVariation.SignedCharacterDifferential
noncomputable section
open Complex LieAlgebra
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}


/-- The two components of the D'' equation in CTW (5.4), written
in the chart of the given Higgs pair. For the signed comparison this
predicate is evaluated at the opposite Higgs pair and opposite tangent. -/
def Correction (w : semiharmonicTriples P) (ζ : Sec J) : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    P.dag i z (ζ.val i z) = ζ.val i z ∧
    DbarAt (ζ.val i) z
      (higgsFactor • (-P.dag i z (w.val.2.2.val i z) +
        (curvePart w).v i z • (higgsFactor • P.H.a i z))) ∧
    ⁅higgsFactor • P.H.a i z,ζ.val i z⁆ = higgsFactor • P.dag i z (w.val.2.1.val i z)

theorem correction_derivative (w : semiharmonicTriples P) (ζ : Sec J)
    (h : Correction w ζ) : Derivative P ζ (velocity w) := by
  apply derivative_of_hermitian
  · intro i z
    by_cases hz : z ∈ (j.e i).target
    · exact (h i z hz).1
    rw [ζ.property.1 i z hz, map_zero]
  · exact fun i z hz => (h i z hz).2

variable [CompactSpace X] [T2Space X]

/-- One semiharmonic representative with its Hermitian correction suffices.
No choice of representatives depending differentiably on the point is used. -/
theorem signed_stationary_of_correction (M : HitchinConnection P D)
    {x : SemiharmonicTangent M} {w : semiharmonicTriples P} {ζ : Sec J}
    (hw : tangentClass M w = x) (hζ : Correction (oppositeTriple w) ζ) :
    signedDifferential M x = 0 := by
  rw [← hw, signed_variation, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨ζ, correction_derivative _ _ hζ⟩

variable {W Y : Type*} [AddCommGroup W] [Module ℂ W] [Zero Y]

/-- The character derivative is measured in the given marked chart. The
only directions tested for a correction are those tangent to its level set. -/
theorem stationary_of_character_corrections (M : HitchinConnection P D)
    (d : W →ₗ[ℂ] SemiharmonicTangent M) (ξ : W → Y)
    (hc : ∀ v, ξ v = 0 → ∃ (w : semiharmonicTriples P) (ζ : Sec J),
      tangentClass M w = d v ∧ Correction (oppositeTriple w) ζ) :
    ∀ v, ξ v = 0 → signedDifferential M (d v) = 0 := by
  intro v hv
  obtain ⟨w,ζ,hw,hζ⟩ := hc v hv
  exact signed_stationary_of_correction M hw hζ

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end
