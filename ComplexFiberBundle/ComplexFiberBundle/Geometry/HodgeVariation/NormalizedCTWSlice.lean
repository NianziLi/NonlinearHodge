import ComplexFiberBundle.Geometry.HodgeVariation.AlignedCTWProduct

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

/-- Data of a normalized configuration chart on a fixed marked surface.
The character coordinate is the signed readout of the centered chart.
All ingredients here belong to this universal chart, independently of
the map classifying the family over its base. -/
structure HarmonicFields (O : FiniteSlices Ω) (i : O.I) (p' : Ω → B)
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
  /-- The Higgs coefficient in the coframe of F.m after pulling the
  solution back by the marking m.α. The configuration u.form precedes
  this change of surface coordinates. -/
  field : Coord (O.d i) → ι → ℂ → L
  /-- Compact adjoint in the very same marked frame. -/
  dagger : Coord (O.d i) → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L
  field_reg : RegularField j 0 field
  dagger_reg : RegularAdjoint j 0 dagger
  /-- At a point of the slice, the second coordinate is its signed
  marked flat class. A solution for that class and the new complex
  structure has both of the preceding coefficients, up to one change
  of frame. -/
  solves : ∀ᶠ y in 𝓝 0, ReadsSolution F c₁ (fun _ => field y)
    (fun _ i z => dagger y i z (field y i z))
    (O.baseExpression i p' N₁ y - O.baseExpression i p' N₁ 0,T₀.symm (χ₀ y))

variable (Z₁ : HarmonicFields O i p' N₁ c₁ T₀ χ₀)

def HarmonicFields.Read {n : ℕ} {T₀ : W ≃L[ℝ] Coord n}
    {χ₀ : Coord (O.d i) → Coord n}
    (Z₁ : HarmonicFields O i p' N₁ c₁ T₀ χ₀) : Prop :=
  let _ := Z₁.nag
  let _ := Z₁.ns
  ∀ l z, z ∈ (j.e l).target → ∀ᶠ y in 𝓝 0, Π₁ y = Π₁ 0 →
    Z₁.u.intertwines Z₁.m l y z ∧ ∃ A : L ≃ₗ[ℂ] L,
      (∀ p q, A ⁅p,q⁆ = ⁅A p,A q⁆) ∧
      Z₁.u.pulled Z₁.m l y z = A ((Pw (T₀.symm (χ₀ y))).H.a l z)

def HarmonicFields.Realizes (R : Coord C'.D.dim → Coord C'.D.dim) : Prop :=
  let _ := Z₁.nag
  let _ := Z₁.ns
  AlignedProduct Z₁.N τ g₁ Z₁.t T₀ Z₁.F χ₀ R

theorem HarmonicFields.realizes
    (hp : N₁.plots (O.dom i) (p' ∘ O.w i))
    (hst : ∀ s : Sec (Qw 0).adjoint, gaugeD (Pw 0) s = 0 → s = 0)
    (hy : F₀' a'.val = 0) (hF : DifferentiableAt ℂ F₀' a'.val)
    (ht : let _ := Z₁.nag; let _ := Z₁.ns; ∀ v, τ.total v = Z₁.t.d (fderiv ℂ F₀' a'.val v))
    (h₀ : χ₀ 0 = 0) (hχ : ContDiffAt ℝ ∞ χ₀ 0)
    (hr : ∀ᶠ u in 𝓝 a', ∀ hu : (H' (C'.c u)).val.val.1 ∈ N'.domain,
      g₁.value (χ₀ (F₀' u.val)) = markedClass N' (H' (C'.c u)).val hu)
    {gen : ℕ} (hg : HasGenus X gen) (h2 : 2 ≤ gen)
    (hrep : Z₁.Read)
    (hR : K'.Retracts R) :
    Z₁.Realizes τ g₁ T₀ R := by
  let _ := Z₁.nag
  let _ := Z₁.ns
  exact aligned_product Z₁.N τ g₁ Z₁.t T₀ hp hst hy hF ht h₀ hχ hr Z₁.ν
    Z₁.rates Z₁.hitchin Z₁.field_reg Z₁.dagger_reg Z₁.solves hg h2
    Z₁.u Z₁.m Z₁.base_reading hrep hR

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end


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
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open OrbitDefect.JointReal OrbitDefect.Unramified
open DeRhamCharts.DifferentialModuli DeRhamCharts.DifferentialModuli.Comparison
open NzLean.VariationNonabelianHodgeStructure NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open Energy.HiggsJets

namespace Coordinates
universe uE

structure FixedFamily (X ι G Y : Type*) [TopologicalSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {d : ℕ} (g₀ : GroupFrame G L d)
    (W : Type*) [NormedAddCommGroup W] where
  j : CurveAtlas X ι
  Q : W → Principal g₀ j Y
  P : ∀ w, HiggsData (Q w).adjoint
  D : ∀ w, PrincipalJet (Q w).adjoint
  c : ∀ w, HitchinConnection (P w) (D w)
  kernel : ∀ w (s : Sec (Q w).adjoint), gaugeD (P w) s = 0 → s = 0

structure NormalizedSlice (X ι G Y : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Y]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {d : ℕ} (g₀ : GroupFrame G L d)
    {Ω B : Type*} [TopologicalSpace B] (O : FiniteSlices Ω) (i : O.I)
    (p : Ω → B) (N : ComplexBase B)
    {n : ℕ} (χ : Coord (O.d i) → Coord n) where
  family : FixedFamily X ι G Y g₀ (EuclideanSpace ℂ (Fin n))
  config : HarmonicFields.{uE,_,_,_,_,_,_,_,_,_} O i p N family.c (euclideanFiber n) χ
  reading : config.Read

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
