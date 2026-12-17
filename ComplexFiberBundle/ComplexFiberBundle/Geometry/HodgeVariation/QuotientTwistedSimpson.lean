import ComplexFiberBundle.Geometry.HodgeVariation.QuotientTangentTwist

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

variable {N} (k : ProductGerm H (flatProduct N L).product C a B b r)


variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {J : AdjointFrames j 𝔤}
  [FiniteDimensional ℂ 𝔤] {P : HiggsData J} {D₀ : PrincipalJet J}
  {M₀ : HitchinConnection P D₀}



namespace JointReading
variable {k} (τ : JointReading k M₀)
variable [T2Space X₀] [CompactSpace X₀]
open ComplexFiberBundle.Geometry.Energy

/-- The operator from flat velocities to the vertical tangent with
the Dolbeault complex structure. -/
def beta : ↥(HolProduct.velocities B s b) ≃ₗ[ℝ] LinearMap.ker τ.π :=
  τ.coordinate.symm.trans ((HitchinTwist.twistEquiv (VerticalHarmonic.A P)
    (VerticalHarmonic.B P) (A_sq P) (B_sq P) (BA P)).trans
      (τ.harmonic.symm.restrictScalars ℝ))

theorem beta_value (u : V P) :
    τ.harmonic (τ.beta (τ.coordinate u)) = twist P u := by
  change τ.harmonic (τ.harmonic.symm (twist P (τ.coordinate.symm (τ.coordinate u)))) = _
  rw [τ.coordinate.symm_apply_apply,τ.harmonic.apply_symm_apply]

theorem beta_complex (v w : ↥(HolProduct.velocities B s b)) :
    τ.representativeRate w = I • τ.representativeRate v ↔ τ.beta w = I • τ.beta v := by
  obtain ⟨u,rfl⟩ := τ.coordinate.surjective v
  have eq : τ.beta (τ.coordinate (VerticalHarmonic.A P u)) = I • τ.beta (τ.coordinate u) := by
    apply τ.harmonic.injective
    rw [map_smul,τ.beta_value,τ.beta_value]
    exact HitchinTwist.twist_intertwines _ _ (A_sq P) (B_sq P) (BA P) u
  rw [← τ.complex_rate,← eq]
  exact ⟨fun h => congrArg τ.beta (τ.rate_injective h),fun h =>
    congrArg τ.representativeRate (τ.beta.injective h)⟩

theorem beta_isometry (u v : V P) :
    g P (τ.harmonic (τ.beta (τ.coordinate u))) (τ.harmonic (τ.beta (τ.coordinate v))) =
      g P u v := by
  rw [τ.beta_value,τ.beta_value,isometry M₀]

theorem recover_ks (q : τ.Lift) (hq : τ.Orthogonal q) (μ : Coord (A.baseDimension r)) :
    τ.ks μ = (2 * Real.sqrt 2)⁻¹ •
      τ.beta (τ.fiberVelocity (Splittings.difference q τ.gm μ)) := by
  apply τ.harmonic.injective
  rw [τ.harmonic_real]
  let δ : LinearMap.ker τ.π := Splittings.difference q τ.gm μ
  have h : τ.fiberVelocity δ = τ.coordinate (τ.harmonic δ) := by
    change τ.fiberVelocity δ = τ.fiberVelocity (τ.harmonic.symm (τ.harmonic δ))
    rw [τ.harmonic.symm_apply_apply]
  erw [h,τ.beta_value]
  exact τ.recover q hq μ

theorem recover_dbar (hc : τ.Corrections) (μ : Coord (A.baseDimension r)) :
    τ.harmonic (τ.ks μ) =
      -(I • VerticalHarmonic.A P (τ.harmonic (τ.antiholomorphic μ))) := by
  rw [τ.dbar hc,← B_apply,← B_apply,BA,BA,map_neg,C_sq,neg_neg,neg_neg]

theorem quotient_twist {R : Coord C.D.dim → Coord C.D.dim}
    (h : k.Retracts R) (hc : τ.Corrections) :
    (∃! T, τ.IsResidual T) ∧ (∃! q, τ.Orthogonal q) ∧
    (∀ v w, τ.representativeRate w = I • τ.representativeRate v ↔ τ.beta w = I • τ.beta v) ∧
    (∀ u v, g P (τ.harmonic (τ.beta (τ.coordinate u))) (τ.harmonic (τ.beta (τ.coordinate v))) =
      g P u v) ∧
    (∀ v, signedDifferential M₀ (τ.total v) = 0 ↔ (fderiv ℝ k.Z a.val v).2 = 0) ∧
    ∀ μ, HasDerivAt (k.arc R μ) (τ.gm.val μ) 0 ∧
      (∀ v, fderiv ℝ k.Z a.val v = (μ,0) ↔ v = τ.gm.val μ) ∧
      τ.harmonic (τ.antiholomorphic μ) =
        I • VerticalHarmonic.A P (τ.harmonic (τ.ks μ)) ∧
      τ.harmonic (τ.ks μ) =
        -(I • VerticalHarmonic.A P (τ.harmonic (τ.antiholomorphic μ))) ∧
      ∀ q, τ.Orthogonal q →
        τ.ks μ = (2 * Real.sqrt 2)⁻¹ •
          τ.beta (τ.fiberVelocity (Splittings.difference q τ.gm μ)) := by
  exact ⟨⟨τ.ksMap,(τ.residue_iff _).mpr rfl,fun _ => (τ.residue_iff _).mp⟩,
    ⟨τ.symplectic,(τ.orthogonal_iff _).mpr rfl,fun _ => (τ.orthogonal_iff _).mp⟩,
    τ.beta_complex,τ.beta_isometry,τ.zero_iff hc,fun μ =>
      ⟨(k.arc_derivative h μ).2.2,actual_velocity (k := k) μ,τ.dbar hc μ,
        τ.recover_dbar hc μ,fun q hq => τ.recover_ks q hq μ⟩⟩

end JointReading
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
