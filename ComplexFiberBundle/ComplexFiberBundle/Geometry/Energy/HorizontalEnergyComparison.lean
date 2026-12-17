import ComplexFiberBundle.Geometry.Energy.HorizontalNormFormula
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
  {K : CompactForm V G}


open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- Lemma 6.28 in the two intrinsic tangent presentations of the
joint moduli problem. The differential in the semiharmonic quotient
is uniquely determined by differentiating the squared Higgs norm on
each first-order deformation. In the marked product, use the Dirichlet
energy on full open conformal germs, with pointwise agreement at every
harmonic point. No lifting of arbitrary tangent vectors to smooth
families of nonlinear solutions is used or asserted. -/
theorem compareHorizontalEnergy {Z : Type*} [TopologicalSpace Z] {n : ℕ} {g : GroupFrame G L n}
    (Q : Principal g j Z) {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
    (C : HitchinConnection P D) {U : Transport X G} (B : Frames V A U (ofHitchin C))
    (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (ν : TeichTangent R.surface) :
    let ξ := markedBaseMap B R hj hl ν
    let e := horizontalDerivative B R hj hl ν
    (Tests C (normDifferential C) ∧ ∀ d, Tests C d → d = normDifferential C) ∧
    (∀ x : SemiharmonicTangent C, ∃ (w : semiharmonicTriples P)
      (F : Family ℝ j) (W : Fields P F), tangentClass C w = x ∧
        FirstVariation w (velocity w) ∧ Velocity W 1 w) ∧
    (∃ m : BeltramiRep j, classOf m = ξ ∧
      Reads B R hj hl (R.lift ν) (baseEquiv j (classOf (direction (line m) 1)),0)) ∧
    (HasHorizontalDerivative B R hj hl (R.lift ν) e ∧
      ∀ r, HasHorizontalDerivative B R hj hl (R.lift ν) r → r = e) ∧
    e = infinitesimalEnergy C (baseEquiv j ξ,0) ∧
    (∀ (F : Family ℝ j) (M N : Partition j), classOf (direction F 1) = ξ →
      HasDerivAt (envelope F C M) e 0 ∧
      HasDerivWithinAt (selected F C M) e (locus F C) 0 ∧
      (∀ s : Parametric.Point F C, higgsNorm F C N s = envelope F C M s.x)) ∧
    ∀ (M : Partition j) (m : BeltramiRep j), classOf m = ξ →
      e = 2 * beltramiInner P M m ∧
      2 * beltramiInner P M m = 4 * (phiMu Q ξ (Quot.mk _ (reference (centralPair Q P)))).re ∧
      ∀ x : SemiharmonicTangent C, IsomonodromicLift B ν x →
        normDifferential C x = 2 * beltramiInner P M m := by
  intro ξ e
  have ht : Tests C (normDifferential C) := (tests_unique C).exists.choose_spec
  have hd : HasHorizontalDerivative B R hj hl (R.lift ν) e :=
    (horizontal_unique B R hj hl ν).exists.choose_spec
  refine ⟨⟨ht,fun _ h => (tests_unique C).unique h ht⟩,?_,reads_line B R hj hl ν,
    ⟨hd,fun _ h => (horizontal_unique B R hj hl ν).unique h hd⟩,horizontal_eq B R hj hl ν,?_,?_⟩
  · intro x
    obtain ⟨w,F,W,hx,hf,hw,_⟩ := tests_exist C x
    exact ⟨w,F,W,hx,hf,hw⟩
  · intro F M N hF
    obtain ⟨d,he,h,hp⟩ := conformal_velocity B R hj hl ν F 1 hF
    exact ⟨(h M).1.hasDerivAt.congr_deriv he,(h M).2.hasDerivWithinAt.congr_deriv he,hp M N⟩
  · intro M m hm
    obtain ⟨he,hq⟩ := adjoint_formula B R hj hl ν M m hm
    rw [class_hamiltonian Q P] at hq
    exact ⟨he,hq,fun x hx => (horizontal_norm B R hj hl ν x hx).trans he⟩

end Horizontal

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
