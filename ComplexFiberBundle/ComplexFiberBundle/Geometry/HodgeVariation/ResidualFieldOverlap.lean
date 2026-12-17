import ComplexFiberBundle.Geometry.HodgeVariation.IntrinsicKSChange
import ComplexFiberBundle.Geometry.HodgeVariation.CrossVelocityDerivative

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
    {s t r : S}
    {N : MarkedNeighborhood A s} {M : MarkedNeighborhood A t}
    {D D' : Type*} {plots : Plots D} {plots' : Plots D'} {U U' : Set S}
    {H : D ≃ Part L A U} {H' : D' ≃ Part L A U'}
    {C : GeometricChart plots} {C' : GeometricChart plots'} {a : C.D.Pts} {a' : C'.D.Pts}
    {B B' : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {b' : B'.D.Pts}

namespace ProductGerm

variable (k : ProductGerm H (flatProduct N L).product C a B b r)
    (k' : ProductGerm H' (flatProduct M L).product C' a' B' b' r)

/-- On an overlap of two markings, a change of charts preserving the
same relative comparison intertwines the two residual fields. -/
theorem ks_cross_change
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hs : SmoothInCharts H plots) (hc : (H (C.c a)).val = (H' (C'.c a')).val)
    {F : Coord C.D.dim → Coord C'.D.dim} (he : F a.val = a'.val)
    (hd : DifferentiableAt ℂ F a.val)
    (hm : ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (u' : C'.D.Pts),
      u.val = z ∧ u'.val = F z ∧ (H (C.c u)).val = (H' (C'.c u')).val) :
    (∀ μ, fderiv ℂ F a.val (k.ksField μ) = k'.ksField μ) ∧
      ∀ v, fderiv ℂ F a.val (k.ksTensor v) = k'.ksTensor (fderiv ℂ F a.val v) := by
  obtain ⟨J,h₂,h₁,_⟩ := k.cross_equiv k' genus hs hc he hd hm
  exact k.ks_velocity_change k' (fderiv ℂ F a.val) J h₂ h₁

variable {k k'}
    {X₀ ι : Type*} [TopologicalSpace X₀] [T2Space X₀] [CompactSpace X₀]
    {j : CurveAtlas X₀ ι} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [FiniteDimensional ℂ 𝔤] {J : AdjointFrames j 𝔤} {P : HiggsData J}
    {D₀ : PrincipalJet J} {M₀ : HitchinConnection P D₀}
    {X₁ κ : Type*} [TopologicalSpace X₁] [T2Space X₁] [CompactSpace X₁]
    {j' : CurveAtlas X₁ κ} {𝔥 : Type*} [LieRing 𝔥] [LieAlgebra ℂ 𝔥]
    [FiniteDimensional ℂ 𝔥] {J' : AdjointFrames j' 𝔥} {P' : HiggsData J'}
    {D₁ : PrincipalJet J'} {M₁ : HitchinConnection P' D₁}
    {τ : k.JointReading M₀} {σ : k'.JointReading M₁}

theorem JointReading.ks_cross
    (ht : τ.TwistedComparison) (ht' : σ.TwistedComparison)
    (genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g)
    (hs : SmoothInCharts H plots) (hc : (H (C.c a)).val = (H' (C'.c a')).val)
    {F : Coord C.D.dim → Coord C'.D.dim} (he : F a.val = a'.val)
    (hd : DifferentiableAt ℂ F a.val)
    (hm : ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (u' : C'.D.Pts),
      u.val = z ∧ u'.val = F z ∧ (H (C.c u)).val = (H' (C'.c u')).val) :
    (∀ μ, fderiv ℂ F a.val (τ.ksMap μ) = σ.ksMap μ) ∧
    ∀ v, fderiv ℂ F a.val (τ.ksMap (τ.π v)) = σ.ksMap (σ.π (fderiv ℂ F a.val v)) := by
  obtain ⟨hb,hv⟩ := k.ks_cross_change k' genus hs hc he hd hm
  constructor
  · intro μ
    rw [τ.ksMap_eq_field ht,σ.ksMap_eq_field ht',hb]
  · intro v
    rw [← τ.ksTensor_eq ht,← σ.ksTensor_eq ht',hv]

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
