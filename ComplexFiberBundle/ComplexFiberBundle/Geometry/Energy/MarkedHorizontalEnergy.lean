import ComplexFiberBundle.Geometry.Energy.HiggsNormDifferential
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

/-- The scalar derivative along a fixed-monodromy product tangent,
tested on all smooth conformal germs reading that tangent.
The test domain includes a germ for every Beltrami class. -/
def HasHorizontalDerivative (τ : R.ProductTangent) (e : ℝ) : Prop :=
  ∀ (M : Partition j) (F : Family ℝ j),
    Reads B R hj hl τ (baseEquiv j (classOf (direction F 1)),0) →
    HasDerivAt (envelope F C M) e 0

omit [T2Space X] [CompactSpace X] in
theorem reads_line (ν : TeichTangent R.surface) :
    ∃ m : BeltramiRep j, classOf m = markedBaseMap B R hj hl ν ∧
      Reads B R hj hl (R.lift ν) (baseEquiv j (classOf (direction (line m) 1)),0) := by
  obtain ⟨m,hm⟩ : ∃ m : BeltramiRep j, classOf m = markedBaseMap B R hj hl ν :=
    Quot.inductionOn (markedBaseMap B R hj hl ν) (fun m => ⟨m,rfl⟩)
  refine ⟨m,hm,?_⟩
  rw [line_class,hm]
  exact reads_horizontal B R hj hl ν

theorem horizontal_unique (ν : TeichTangent R.surface) :
    ∃! e : ℝ, HasHorizontalDerivative B R hj hl (R.lift ν) e := by
  have h : HasHorizontalDerivative B R hj hl (R.lift ν)
      (conformal C (baseEquiv j (markedBaseMap B R hj hl ν))) := by
    intro M F hr
    have he := congrArg Prod.fst (reads_unique B R hj hl hr (reads_horizontal B R hj hl ν))
    dsimp only at he
    rw [← he]
    obtain ⟨d,hd,he⟩ := Parametric.differential F C
    exact (hd M).hasDerivAt.congr_deriv (he 1)
  refine ⟨_,h,?_⟩
  intro e he
  obtain ⟨m,_,hm⟩ := reads_line B R hj hl ν
  obtain ⟨M⟩ := partition_exists j
  exact (he M (line m) hm).unique (h M (line m) hm)

def horizontalDerivative (ν : TeichTangent R.surface) : ℝ :=
  (horizontal_unique B R hj hl ν).exists.choose

theorem horizontal_eq (ν : TeichTangent R.surface) :
    horizontalDerivative B R hj hl ν =
      infinitesimalEnergy C (baseEquiv j (markedBaseMap B R hj hl ν),0) := by
  obtain ⟨m,hm,hr⟩ := reads_line B R hj hl ν
  obtain ⟨M⟩ := partition_exists j
  have h := (horizontal_unique B R hj hl ν).exists.choose_spec M (line m) hr
  obtain ⟨d,hd,he⟩ := Parametric.differential (line m) C
  have he' := he 1
  rw [line_class,hm] at he'
  exact h.unique ((hd M).hasDerivAt.congr_deriv he')

theorem horizontal_norm (ν : TeichTangent R.surface) (x : SemiharmonicTangent C)
    (hx : IsomonodromicLift B ν x) :
    normDifferential C x = horizontalDerivative B R hj hl ν := by
  obtain ⟨M⟩ := partition_exists j
  rw [normDifferential_eq C M,horizontal_eq,infinitesimalEnergy_eq C M]
  exact quotient_horizontal B hj hl ν x hx M M

end Horizontal

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
