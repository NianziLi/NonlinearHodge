import ComplexFiberBundle.Geometry.HodgeVariation.CanonicalCharacterTwist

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

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}


variable {t : S} (N : MarkedNeighborhood A s) (M : MarkedNeighborhood A t)
    {H : D ≃ Part L A U} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}


namespace ProductGerm

section

variable {T : HolProduct L A s} (k : ProductGerm H T C a B b r)

/-- The antiholomorphic part of the stationary-character lift. -/
def gmBar (μ : Coord (A.baseDimension r)) : Coord C.D.dim :=
  (2:ℝ)⁻¹ • (k.E.symm (μ,0) + I • k.E.symm (I • μ,0))

/-- Rotate the marked vertical velocity in the character variety before
bringing it back into the Dolbeault chart. -/
def characterTurn (v : Coord C.D.dim) : Coord C.D.dim :=
  k.E.symm (0,(I • (k.E v).2 : ↥(verticalTangent B s b)))

/-- The residual field written using only the comparison differential.
It does not involve a representative, a harmonic reduction or a joint
tangent identification. -/
def ksField (μ : Coord (A.baseDimension r)) : Coord C.D.dim :=
  -(I • k.characterTurn (k.gmBar μ))

end

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)


variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {M₀ : HitchinConnection P D₀}



namespace JointReading
variable {k} (τ : JointReading k M₀)
variable [T2Space X₀] [CompactSpace X₀]
open ComplexFiberBundle.Geometry.Energy


/-- Read the complex structure of the character fiber from the
twisting isometry, also when its domain is zero. -/
theorem compatible_of_twisted (ht : τ.TwistedComparison) : τ.Compatible := by
  obtain ⟨β,hβ,_⟩ := ht.2
  have he (u : V P) : β (τ.coordinate u) = τ.beta (τ.coordinate u) :=
    τ.harmonic.injective ((hβ u).trans (τ.beta_value u).symm)
  intro u
  have h : τ.beta (τ.coordinate (VerticalHarmonic.A P u)) = I • τ.beta (τ.coordinate u) := by
    apply (τ.beta_complex _ _).mp
    exact τ.complex_rate u
  rw [← he,← he] at h
  have hh := β.injective (h.trans (map_smul β I (τ.coordinate u)).symm)
  exact congrArg Subtype.val hh

theorem harmonic_characterTurn (h : τ.Compatible) (v : LinearMap.ker τ.π) :
    (τ.harmonic.symm (VerticalHarmonic.A P (τ.harmonic v))).val =
      k.characterTurn v.val := by
  have he := h (τ.harmonic v)
  have hv : τ.coordinate (τ.harmonic v) = τ.fiberVelocity v := by
    change τ.fiberVelocity (τ.harmonic.symm (τ.harmonic v)) = _
    rw [τ.harmonic.symm_apply_apply]
  rw [hv] at he
  apply k.E.injective
  rw [characterTurn,k.E.apply_symm_apply]
  refine Prod.ext ?_ (Subtype.ext he)
  rw [← τ.projected]
  exact (τ.harmonic.symm _).property

/-- The vertical residue of the actual Higgs field is recovered in the
quotient chart from the normalized marked differential alone. -/
theorem ksMap_eq_field (ht : τ.TwistedComparison) (μ : Coord (A.baseDimension r)) :
    τ.ksMap μ = k.ksField μ := by
  obtain ⟨_,_,_,_,hks,_⟩ := ht.2
  change (τ.ks μ).val = -(I • k.characterTurn (τ.antiholomorphic μ).val)
  rw [← τ.harmonic_characterTurn (τ.compatible_of_twisted ht)]
  have he := congrArg τ.harmonic.symm (hks μ)
  rw [τ.harmonic.symm_apply_apply,map_neg,map_smul] at he
  rw [he]
  rfl

theorem intrinsic_residue (ht : τ.TwistedComparison)
    (R : Coord (A.baseDimension r) →L[ℂ] Coord C.D.dim) :
    τ.IsResidual R ↔ ∀ μ, R μ = k.ksField μ := by
  rw [τ.residue_iff]
  exact ⟨fun h μ => by rw [h,τ.ksMap_eq_field ht],fun h => ContinuousLinearMap.ext fun μ =>
    (h μ).trans (τ.ksMap_eq_field ht μ).symm⟩

end JointReading
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
