import ComplexFiberBundle.Geometry.HodgeVariation.MarkedEnergyTwist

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


def stretch (P : HiggsData J) (u : V P) : ℝ :=
  let z := VerticalHarmonic.A P u - VerticalHarmonic.B P u
  Real.sqrt (g P z z / g P u u)

theorem gap_square (c : HitchinConnection P D₀) (u : V P) :
    g P (VerticalHarmonic.A P u - VerticalHarmonic.B P u)
      (VerticalHarmonic.A P u - VerticalHarmonic.B P u) = 2 * g P u u := by
  have hz : g P u (VerticalHarmonic.C P u) = 0 := by
    have he := g_C P c u (VerticalHarmonic.C P u)
    rw [C_sq,map_neg,g_symm P c (VerticalHarmonic.C P u) u] at he
    linarith
  have hs : g P (VerticalHarmonic.A P u) (VerticalHarmonic.B P u) = 0 := by
    rw [← g_A P c,A_sq,map_neg,LinearMap.neg_apply,AB,hz,neg_zero]
  rw [map_sub (g P),LinearMap.sub_apply,map_sub,map_sub,g_A P c,g_B P c,
    g_symm P c (VerticalHarmonic.B P u) (VerticalHarmonic.A P u),hs]
  ring

theorem stretch_nonzero (c : HitchinConnection P D₀) {u : V P} (hu : u ≠ 0) :
    stretch P u = Real.sqrt 2 := by
  have h := g_pos P c hu
  change Real.sqrt (_ / g P u u) = _
  rw [gap_square c,mul_div_cancel_right₀ _ h.ne']

theorem stretch_zero : stretch P 0 = 0 := by
  simp [stretch]

def radius (P : HiggsData J) : ℝ := sSup (Set.range (stretch P))

theorem radius_cases (c : HitchinConnection P D₀) :
    (radius P = Real.sqrt 2 ∧ ∃ u : V P, u ≠ 0) ∨
    (radius P = 0 ∧ ∀ u : V P, u = 0) := by
  by_cases hn : ∃ u : V P, u ≠ 0
  · refine Or.inl ⟨?_,hn⟩
    obtain ⟨u,hu⟩ := hn
    have h : IsGreatest (Set.range (stretch P)) (Real.sqrt 2) := by
      refine ⟨⟨u,stretch_nonzero c hu⟩,?_⟩
      rintro a ⟨v,rfl⟩
      by_cases hv : v = 0
      · rw [hv,stretch_zero]; exact Real.sqrt_nonneg _
      · exact (stretch_nonzero c hv).le
    exact h.csSup_eq
  · push Not at hn
    refine Or.inr ⟨?_,hn⟩
    have h : IsGreatest (Set.range (stretch P)) 0 := by
      refine ⟨⟨0,stretch_zero⟩,?_⟩
      rintro a ⟨v,rfl⟩
      rw [hn v,stretch_zero]
    exact h.csSup_eq

/-- Reciprocal twisted Simpson identities. The fiberwise operator
norm is computed for the harmonic metric. On a zero tangent space
the differences and the Higgs field vanish. -/
def TwistedComparison : Prop :=
  (radius P = Real.sqrt 2 ∧ (∃ u : V P, u ≠ 0) ∨
    radius P = 0 ∧ (∀ u : V P, u = 0) ∧
      (∀ v : ↥(verticalTangent B s b), v = 0) ∧
      (∀ v : LinearMap.ker τ.π, v = 0)) ∧
  ∃ β : ↥(verticalTangent B s b) ≃ₗ[ℂ] LinearMap.ker τ.π,
    (∀ u : V P, τ.harmonic (β (τ.coordinate u)) =
      (Real.sqrt 2)⁻¹ • (u + VerticalHarmonic.C P u)) ∧
    (∀ u v, g P (τ.harmonic (β (τ.coordinate u))) (τ.harmonic (β (τ.coordinate v))) =
      g P u v) ∧
    (∀ μ, τ.harmonic (τ.antiholomorphic μ) =
      I • VerticalHarmonic.A P (τ.harmonic (τ.ks μ))) ∧
    (∀ μ, τ.harmonic (τ.ks μ) =
      -(I • VerticalHarmonic.A P (τ.harmonic (τ.antiholomorphic μ)))) ∧
    ∀ (q : τ.Lift), τ.Orthogonal q → ∀ μ,
      τ.fiberVelocity (Splittings.difference q τ.gm μ) =
        (2 * radius P) • β.symm (τ.ks μ) ∧
      τ.ks μ = (2 * radius P)⁻¹ • β (τ.fiberVelocity (Splittings.difference q τ.gm μ))

theorem twisted_comparison (hc : τ.Corrections) (h : τ.Compatible) :
    τ.TwistedComparison := by
  have hz (he : ∀ u : V P, u = 0) :
      (∀ v : ↥(verticalTangent B s b), v = 0) ∧
      (∀ v : LinearMap.ker τ.π, v = 0) := by
    constructor
    · intro v
      obtain ⟨u,hu⟩ := τ.coordinate.surjective v
      exact hu.symm.trans ((congrArg τ.coordinate (he u)).trans (map_zero _))
    · intro v
      exact τ.harmonic.injective ((he _).trans (map_zero _).symm)
  constructor
  · rcases radius_cases M₀ with h₁|⟨h₁,h₂⟩
    · exact Or.inl h₁
    · exact Or.inr ⟨h₁,h₂,hz h₂⟩
  refine ⟨τ.betaComplex h,τ.beta_value,τ.beta_isometry,τ.dbar hc,τ.recover_dbar hc,?_⟩
  intro q hq μ
  rcases radius_cases M₀ with ⟨h₁,_⟩|⟨_,h₂⟩
  · rw [h₁]
    refine ⟨?_,τ.recover_ks q hq μ⟩
    let β := (τ.betaComplex h).restrictScalars ℝ
    apply β.injective
    rw [map_smul]
    change β (τ.fiberVelocity (Splittings.difference q τ.gm μ)) =
      (2 * Real.sqrt 2) • (τ.betaComplex h) ((τ.betaComplex h).symm (τ.ks μ))
    rw [LinearEquiv.apply_symm_apply,τ.recover_ks q hq μ,
      smul_inv_smul₀ (by positivity : (2:ℝ) * Real.sqrt 2 ≠ 0)]
    rfl
  · obtain ⟨h₁,h₃⟩ := hz h₂
    exact ⟨(h₁ _).trans (h₁ _).symm,(h₃ _).trans (h₃ _).symm⟩

end JointReading
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
