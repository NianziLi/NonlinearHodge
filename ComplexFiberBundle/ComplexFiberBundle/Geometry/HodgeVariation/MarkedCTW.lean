import ComplexFiberBundle.Geometry.HodgeVariation.CharacterCorrections
import ComplexFiberBundle.Geometry.HodgeVariation.HarmonicVerticalKernel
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



open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  (M : HitchinConnection P D) (θ : Y ≃ₗ[ℂ] SemiharmonicTangent M)
  (χ : Y → W) (y : Y)

/-- The Hermitian and D'' components of CTW equation (5.4) in the
joint chart at the opposite Higgs pair. Only isomonodromic
semiharmonic directions are tested. -/
def SliceCorrection : Prop :=
  ∀ w : semiharmonicTriples P, fderiv ℝ χ y (θ.symm (tangentClass M w)) = 0 →
    ∃ ζ : Sec J, Correction (oppositeTriple w) ζ

variable (ν : FlatQuotient (oppositeData P) → W)

/-- The first variation in a normalized semiharmonic slice, in a
character chart whose tangent readout is ν. -/
def SliceDerivative : Prop :=
  ∀ w : semiharmonicTriples P,
    fderiv ℝ χ y (θ.symm (tangentClass M w)) =
      ν ((exactForms (oppositeData P)).mkQ (velocity (oppositeTriple w)))

variable [T2Space X] [CompactSpace X]

theorem slice_correction_of_derivative
    (h : SliceDerivative M θ χ y ν)
    (hν : ∀ b, FlatAtFirstOrder (oppositeData P) b →
      ν ((exactForms (oppositeData P)).mkQ b) = 0 →
        (exactForms (oppositeData P)).mkQ b = 0) :
    SliceCorrection M θ χ y := by
  intro w hw
  rw [h w] at hw
  obtain ⟨ζ,hζ,he⟩ := hermitian_of_exact (oppositeTriple w)
    (hν _ (velocityFlat _) hw)
  exact ⟨ζ,fun i z hz => ⟨hζ i z,he i z hz⟩⟩

theorem signed_rate_velocity (u : V P) :
    ∃ w : semiharmonicTriples P, tangentClass M w = (intoKernel M u).val ∧
      signedRate P u = velocity (oppositeTriple w) := by
  have hs := (semiharmonic_at_zero P _ _).mpr (SignedFiber.harmonic_pair u)
  refine ⟨RotateSemiharmonicLift.representative hs,rfl,?_⟩
  rw [← opposite_velocity,← compact_vertical]
  apply congrArg (conjugateForm P)
  apply form_ext
  intro i z _
  rw [velBar,velHol,curvePart_representative]
  have hM : beltramiHiggs P (zeroBase j) i z = 0 := zero_smul ℂ _
  rw [hM,add_zero,map_zero,sub_zero,add_comm (P.dag i z _)]
  exact ⟨rfl,rfl⟩

theorem slice_vertical (h : SliceDerivative M θ χ y ν) (u : V P) :
    fderiv ℝ χ y (θ.symm (intoKernel M u).val) =
      ν ((exactForms (oppositeData P)).mkQ (signedRate P u)) := by
  obtain ⟨w,hw,he⟩ := signed_rate_velocity M u
  rw [← hw,h w,he]

theorem slice_complex (h : SliceDerivative M θ χ y ν)
    (hν : ∀ b, FlatAtFirstOrder (oppositeData P) b →
      ν (I • (exactForms (oppositeData P)).mkQ b) =
        I • ν ((exactForms (oppositeData P)).mkQ b)) (u : V P) :
    fderiv ℝ χ y (θ.symm (intoKernel M (A P u)).val) =
      I • fderiv ℝ χ y (θ.symm (intoKernel M u).val) := by
  obtain ⟨w,_,he⟩ := signed_rate_velocity M u
  rw [slice_vertical M θ χ y ν h,slice_vertical M θ χ y ν h,
    (signed_rotation M u).2,he,hν _ (velocityFlat _)]

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end
