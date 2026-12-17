import ComplexFiberBundle.Geometry.HodgeVariation.ActualFiberTransition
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
open RelativeJoint.Coordinates
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
open ComplexFiberBundle.Geometry.Energy.HiggsJets

variable {t : S} {B B' : QuotientChart L (curveCoordinates A)}
    {b : B.D.Pts} {b' : B'.D.Pts}
    {E : SmoothPart L (curveCoordinates A) → ℝ}

namespace ProductGerm

variable {N : MarkedNeighborhood A s} {H : D ≃ Part L A U}
    {C : GeometricChart plots} {a : C.D.Pts} {r : S}
    {k : ProductGerm H (flatProduct N L).product C a B b r}

variable {X₀ ι : Type*} [TopologicalSpace X₀] {j : CurveAtlas X₀ ι}
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    {G₀ Y₀ : Type*} [TopologicalSpace G₀] [Group G₀] [IsTopologicalGroup G₀]
    [TopologicalSpace Y₀] {n : ℕ} {g₀ : GroupFrame G₀ 𝔤 n} {Q : Principal g₀ j Y₀}
    {P : HiggsData Q.adjoint} {D₀ : PrincipalJet Q.adjoint}
    {M₀ : HitchinConnection P D₀}
    [T2Space X₀] [CompactSpace X₀]

namespace JointReading
variable (τ : JointReading k M₀)
    (c : FiberCoordinates B s b)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {y : Y} {θ : Y ≃ₗ[ℂ] SemiharmonicTangent M₀}
    {χ : Y → Coord c.n} {F₀ : Coord C.D.dim → Y}
    {ν : characterTangent (oppositeData P) ≃ₗ[ℂ] Coord c.n}
    {p : Coord c.n → ℝ}
    {J : FiberSpace L (curveCoordinates A) s ≃ FiberSpace L (curveCoordinates A) t}
    {F : Coord B.D.dim → Coord B'.D.dim}

/-- The energy on the relative space is evaluated on the actual
fiber. Its chart need not be centered at the marking of the slice. -/
def ActualMetric (E : SmoothPart L (curveCoordinates A) → ℝ) : Prop :=
  let x := H (C.c a)
  let J := (fiberCoordinate N L ⟨x.val.val.1,k.mem⟩).symm
  ∀ (B' : QuotientChart L (curveCoordinates A)) (b' : B'.D.Pts),
    chartPoint B' b' = x.val →
    (∃ F, OverTransition J B B' b b' F) ∧
    ∀ F, OverTransition J B B' b b' F → ∀ u v : V P,
      characterMetric E B' b'.val (fderiv ℂ F b.val (τ.coordinate u).val)
        (fderiv ℂ F b.val (τ.coordinate v).val) = g P u v

theorem actual_metric
    (hE : SmoothEnergy E) (h₀ : χ y = 0) (hs : τ.Slice F₀ θ y χ c.ψ)
    (hν : SliceRates M₀ θ χ y ν)
    (hfixed : FixedHitchinPotential (Q := Q) P ν p)
    (he : EnergyReadout E c
      (fiberCoordinate N L ⟨(H (C.c a)).val.val.1,k.mem⟩).symm p) :
    τ.ActualMetric E := by
  unfold ActualMetric
  intro x J B' b' hb'
  exact ⟨Universal.actual_transition k B' b' hb',
    fun _ h => τ.character_metric c hE h₀ hs hν hfixed he h⟩

end JointReading
end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
