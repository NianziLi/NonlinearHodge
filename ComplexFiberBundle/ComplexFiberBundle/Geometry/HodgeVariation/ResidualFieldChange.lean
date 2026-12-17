import ComplexFiberBundle.Geometry.HodgeVariation.IntrinsicResidualField
import ComplexFiberBundle.Geometry.HodgeVariation.ProductVelocityGerm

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

variable {T : HolProduct L A s}
    {C' : GeometricChart plots} {a' : C'.D.Pts}
    {B' : QuotientChart L (curveCoordinates A)} {b' : B'.D.Pts}
    (k : ProductGerm H T C a B b r) (k' : ProductGerm H T C' a' B' b' r)

theorem gmBar_change (hr : ParamStable plots) (hc : C.c a = C'.c a')
    (μ : Coord (A.baseDimension r)) :
    fderiv ℂ (C.transition C') a.val (k.gmBar μ) = k'.gmBar μ := by
  unfold gmBar
  rw [← Complex.coe_smul,← Complex.coe_smul (2:ℝ)⁻¹,map_smul,map_add,map_smul,
    k.lift_change k' hr hc,k.lift_change k' hr hc]

theorem characterTurn_change (hr : ParamStable plots) (hc : C.c a = C'.c a')
    (v : Coord C.D.dim) :
    fderiv ℂ (C.transition C') a.val (k.characterTurn v) =
      k'.characterTurn (fderiv ℂ (C.transition C') a.val v) := by
  apply k'.E.injective
  unfold characterTurn
  rw [k'.E.apply_symm_apply]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [k.base_velocity_change k' hr hc,k.E.apply_symm_apply]
  · rw [k.velocity_change k' hr hc,k.E.apply_symm_apply]
    change fderiv ℂ (B.transition B') b.val (I • (k.E v).2.val) =
      I • (k'.E (fderiv ℂ (C.transition C') a.val v)).2.val
    rw [map_smul,k.velocity_change k' hr hc]

theorem ksField_change (hr : ParamStable plots) (hc : C.c a = C'.c a')
    (μ : Coord (A.baseDimension r)) :
    fderiv ℂ (C.transition C') a.val (k.ksField μ) = k'.ksField μ := by
  unfold ksField
  rw [map_neg,map_smul,k.characterTurn_change k' hr hc,k.gmBar_change k' hr hc]

section

variable {N} {k₀ : ProductGerm H (flatProduct N L).product C a B b r}
    {k₁ : ProductGerm H (flatProduct N L).product C' a' B' b' r}
    {X₀ ι : Type*} [TopologicalSpace X₀] [T2Space X₀] [CompactSpace X₀]
    {j : CurveAtlas X₀ ι} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [FiniteDimensional ℂ 𝔤] {J : AdjointFrames j 𝔤} {P : HiggsData J}
    {D₀ : PrincipalJet J} {M₀ : HitchinConnection P D₀}
    {X₁ κ : Type*} [TopologicalSpace X₁] [T2Space X₁] [CompactSpace X₁]
    {j' : CurveAtlas X₁ κ} {𝔥 : Type*} [LieRing 𝔥] [LieAlgebra ℂ 𝔥]
    [FiniteDimensional ℂ 𝔥] {J' : AdjointFrames j' 𝔥} {P' : HiggsData J'}
    {D₁ : PrincipalJet J'} {M₁ : HitchinConnection P' D₁}
    {τ : k₀.JointReading M₀} {σ : k₁.JointReading M₁}

/-- On overlaps the two independently obtained residue maps transform
by the Dolbeault chart derivative. -/
theorem JointReading.ksMap_change (ht : τ.TwistedComparison) (hs : σ.TwistedComparison)
    (hr : ParamStable plots) (hc : C.c a = C'.c a') (μ : Coord (A.baseDimension r)) :
    fderiv ℂ (C.transition C') a.val (τ.ksMap μ) = σ.ksMap μ := by
  rw [τ.ksMap_eq_field ht,σ.ksMap_eq_field hs,k₀.ksField_change k₁ hr hc]

theorem JointReading.ksTensor_change (ht : τ.TwistedComparison) (hs : σ.TwistedComparison)
    (hr : ParamStable plots) (hc : C.c a = C'.c a') (v : Coord C.D.dim) :
    fderiv ℂ (C.transition C') a.val (τ.ksMap (τ.π v)) =
      σ.ksMap (σ.π (fderiv ℂ (C.transition C') a.val v)) := by
  rw [JointReading.ksMap_change ht hs hr hc,τ.projected,σ.projected,k₀.base_velocity_change k₁ hr hc]

end
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
