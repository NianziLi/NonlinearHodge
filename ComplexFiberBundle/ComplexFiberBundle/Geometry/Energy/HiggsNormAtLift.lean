import ComplexFiberBundle.Geometry.Energy.MarkedHorizontalEnergy
import Mathlib.Analysis.SpecialFunctions.Exponential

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

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Horizontal
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {K : CompactForm V G} {C : HitchinConnection P D}


variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {U : Transport X G} (B : Frames V A U (ofHitchin C))
  (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
  (ν : TeichTangent R.surface)

variable {E T Y H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [TopologicalSpace H]
  {IY : ModelWithCorners ℝ T H} [TopologicalSpace Y] [ChartedSpace H Y]

/-- On the entire joint tangent, the squared-norm differential
computes the manifold derivative for any smooth deformation
representing that tangent in a fixed compact reduction. -/
theorem norm_at_lift {F : Family E j}
    (W : Fields P F) (b : Y → E) (y : Y) (hb : b y = 0)
    (A₁ : TangentSpace IY y →L[ℝ] E) (hA : HasMFDerivAt IY 𝓘(ℝ,E) b y A₁)
    (M : Partition j) (v : TangentSpace IY y) (w : semiharmonicTriples P)
    (hw : Velocity W (A₁ v) w) (hx : IsomonodromicLift B ν (tangentClass C w)) :
    MDifferentiableAt IY 𝓘(ℝ,ℝ) (normValue W M ∘ b) y ∧
    mfderiv IY 𝓘(ℝ,ℝ) (normValue W M ∘ b) y v = horizontalDerivative B R hj hl ν := by
  obtain ⟨d,h⟩ := manifold_norm C W b y hb A₁ hA M
  exact ⟨d,(h v w hw).trans (horizontal_norm B R hj hl ν _ hx)⟩

/-- On the fixed monodromy leaf, the pulled-back function is allowed to
come from a pointwise choice of harmonic reductions. -/
theorem norm_on_leaf (F : Family E j) (W : Y → Parametric.Point F C)
    (y : Y) (h : (W y).x = 0)
    (A₁ : TangentSpace IY y →L[ℝ] E)
    (hA : HasMFDerivAt IY 𝓘(ℝ,E) (fun z => (W z).x) y A₁)
    (v : TangentSpace IY y) (hv : classOf (direction F (A₁ v)) = markedBaseMap B R hj hl ν)
    (N : Y → Partition j) :
    let e := fun z => higgsNorm F C (N z) (W z)
    MDifferentiableAt IY 𝓘(ℝ,ℝ) e y ∧
    mfderiv IY 𝓘(ℝ,ℝ) e y v = horizontalDerivative B R hj hl ν := by
  obtain ⟨d,hd,he⟩ := nonlinearEnergyPullback F C W y h A₁ hA
  refine ⟨(hd N).mdifferentiableAt,?_⟩
  rw [(hd N).mfderiv,horizontal_eq,← hv]
  exact he v

/-- For every nonlinear parameter family the derivative on the open
parameter space agrees with that on the actual solution locus. -/
theorem conformal_velocity (F : Family E j) (v : E)
    (hv : classOf (direction F v) = markedBaseMap B R hj hl ν) :
    ∃ d : E →L[ℝ] ℝ, d v = horizontalDerivative B R hj hl ν ∧
      (∀ M : Partition j, HasFDerivAt (envelope F C M) d 0 ∧
        HasFDerivWithinAt (selected F C M) d (locus F C) 0) ∧
      ∀ (M N : Partition j) (s : Parametric.Point F C),
        higgsNorm F C N s = envelope F C M s.x := by
  obtain ⟨d,hd,he⟩ := physical_differential F C
  exact ⟨d,by rw [he,hv,horizontal_eq],hd,physical_extension F C⟩

end Horizontal

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
