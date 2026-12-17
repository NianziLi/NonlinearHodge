import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedCTWSlice

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction


open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
variable {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open NzLean.VariationNonabelianHodgeStructure.LiftComparison
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open GaugeEnergy

variable {p : X} {κ : Type*} {N : ParallelCover X p κ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℝ Z]
  [ChartedSpace Z G] [LieGroup 𝓘(ℂ, Z) ∞ G]
  {K : CompactForm Z G} [ConnectedSpace X]

open ProductVariation
namespace Coordinates
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open DeRhamCharts.DifferentialModuli DeRhamCharts.DifferentialModuli.Comparison
open NzLean.VariationNonabelianHodgeStructure NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
variable {Y' S G' : Type*} [TopologicalSpace Y'] [TopologicalSpace S]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    {n' : ℕ} {e : OpenPartialHomeomorph G' (Coord n')}
    {f : Y' → S} {𝒜 : SmoothProjectiveCurves f} {L' : ComplexLieChart e}
    {D' : Type*} {plots : Plots D'} {U : Set S} {s : S}
    {N' : MarkedNeighborhood 𝒜 s} {H' : D' ≃ Part L' 𝒜 U}
    {C' : GeometricChart plots} {a' : C'.D.Pts}
    {B' : QuotientChart L' (curveCoordinates 𝒜)} {b' : B'.D.Pts} {r : S}
    {K' : ProductGerm H' (flatProduct N' L').product C' a' B' b' r}

open OrbitDefect.JointReal OrbitDefect.Unramified

variable {Ω B E : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {O : FiniteSlices Ω} {i : O.I} {p' : Ω → B} {N₁ : ComplexBase B}
    {σ : Coord (O.d i) → E}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {Qw : W → Principal g₀ j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}
    {c₁ : ∀ w, HitchinConnection (Pw w) (Dw w)}
    (N₀ : Partition j)
    (τ : K'.JointReading (c₁ 0))
    (g₁ : ProductGerm.FiberCoordinates B' s b')
    (t : O.TangentData i p' N₁ (c₁ 0) σ)
    (T₀ : W ≃L[ℝ] Coord g₁.n)
    {F₀' : Coord C'.D.dim → Coord (O.d i)}
    {χ₀ : Coord (O.d i) → Coord g₁.n}
    {R : Coord C'.D.dim → Coord C'.D.dim}

local notation "M₁" => Coord (N₁.dim (p' (O.label i 0)))
local notation "Π₁" => O.baseExpression i p' N₁

universe uE

/-- The raw coordinates of the simultaneous, normalized configuration
slice, its marking on the surface and the fixed-curve metric identities. -/
structure RawCoordinates (O : FiniteSlices Ω) (i : O.I) (p' : Ω → B)
    (N₁ : ComplexBase B) (c₁ : ∀ w, HitchinConnection (Pw w) (Dw w))
    {n : ℕ} (T₀ : W ≃L[ℝ] Coord n) (χ₀ : Coord (O.d i) → Coord n) where
  E : Type uE
  [nag : NormedAddCommGroup E]
  [ns : NormedSpace ℂ E]
  σ : Coord (O.d i) → E
  t : O.TangentData i p' N₁ (c₁ 0) σ
  N : Partition j
  F : Family (Coord (N₁.dim (p' (O.label i 0)))) j
  u : SliceValues (Pw 0) σ t.r
  m : SliceMotion j (Coord (O.d i))
  base_reading : BaseReading t u m F
  ν : characterTangent (oppositeData (Pw 0)) ≃ₗ[ℂ] Coord n
  rates : SliceRates (c₁ 0) t.d χ₀ 0 ν
  hitchin : FixedHitchinPotential (Q := Qw 0) (Pw 0) ν
    (fun z => fixedNorm N (Pw (T₀.symm z)))

variable {a : ℕ} {T : W ≃L[ℝ] Coord a} {χ : Coord (O.d i) → Coord a}
    (Z₀ : RawCoordinates.{uE,_,_,_,_,_,_,_,_,_} O i p' N₁ c₁ T χ)

def RawCoordinates.withSolution
    (b : Coord (O.d i) → ι → ℂ → L)
    (d : Coord (O.d i) → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L)
    (hb : RegularField j 0 b) (hd : RegularAdjoint j 0 d)
    (hs : ∀ᶠ y in 𝓝 0,
      ReadsSolution Z₀.F c₁
        (fun _ => b y) (fun _ i z => d y i z (b y i z))
        (Π₁ y - Π₁ 0,T.symm (χ y))) :
    HarmonicFields.{uE,_,_,_,_,_,_,_,_,_} O i p' N₁ c₁ T χ := by
  let _ := Z₀.nag
  let _ := Z₀.ns
  exact { E := Z₀.E
          σ := Z₀.σ
          t := Z₀.t
          N := Z₀.N
          F := Z₀.F
          u := Z₀.u
          m := Z₀.m
          base_reading := Z₀.base_reading
          ν := Z₀.ν
          rates := Z₀.rates
          hitchin := Z₀.hitchin
          field := b
          dagger := d
          field_reg := hb
          dagger_reg := hd
          solves := hs }

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
