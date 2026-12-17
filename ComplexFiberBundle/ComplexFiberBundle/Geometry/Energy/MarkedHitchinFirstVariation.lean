import ComplexFiberBundle.Geometry.Energy.MarkedHitchinEnergy
import ComplexFiberBundle.Geometry.Energy.HitchinGermIntegration

/-!
Li–Sheng, Lemma 6.28. Use tangent vectors represented by smooth pointed
solution germs, with their true projection to the marked product. No
choice of a semiharmonic slice or a differentiable family of holonomy
conjugators is needed. The result is independent of the marking velocity
representative, of the partition, and of the path realizing the product
tangent.
-/
noncomputable section
open Complex LieAlgebra Filter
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
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {F : ℝ → Transport X G} {K : CompactForm V G} {C : HitchinConnection P D}
  (B : Frames V A (F 0) (ofHitchin C)) (W : HiggsCurve V A F)
  {R : ReducedSurface V A (F 0) K} (H : MetricJet.Germ P)

open MeasureTheory

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsSemisimple ℂ L]

/- Horizontality is tested in the actual group-valued character tangent.
In particular, higher order changes of the character do not matter. -/
omit [T2Space X] [CompactSpace X] [IsSemisimple ℂ L] in
theorem horizontal_primitive (hc : W.HitchinThrough R) (ν : TeichTangent R.surface)
    (hh : jointProjection W hc = R.lift ν) :
    ∃ u : Sec J, Derivative P u (B.oneForm W.aTr) := by
  have hd : holonomyDifferential W.aTr = 0 := by
    rw [holonomyDifferential_curve W.regular W.aTr W.firstCoeff_eq]
    change evaluateCharacter V A (F 0) (jointProjection W hc).2.val = 0
    rw [hh]
    exact map_zero _
  obtain ⟨s,hs⟩ := primitive_of_stationary W.aTr hd
  exact ⟨B.toSection s,B.primitive W.aTr s hs⟩

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsSemisimple ℂ L]
  [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
theorem at_center (hc : W.HitchinThrough R) (h : Describes B W H)
    (hj : CenterCompatible B R) (M : Partition j) :
    energy B W M 0 = 2 * M.integral (fun i z =>
      (killingForm ℂ L (P.H.a i z) (P.dag i z (P.H.a i z))).re) := by
  unfold energy Partition.integral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (M.compact a).measurableSet
  intro z hz
  let i := (M.win a).idx
  have ht := M.inside a hz
  have he : area B W i (0,z) =
      2 * (killingForm ℂ L (P.H.a i z) (P.dag i z (P.H.a i z))).re := by
    change wedgeDensity (field B W i z 0) (rotated B W i z 0) = _
    rw [show rotated B W i z 0 = _ from funext (rotated_center B W hc hj i z ht),
        show field B W i z 0 = _ from funext (field_center B W H h i z ht)]
    exact wedge_center P i z
  dsimp only
  rw [he,mul_left_comm]

theorem differential (hc : W.HitchinThrough R) (h : Describes B W H)
    (hj : CenterCompatible B R) (hl : InverseChartsSmooth B) (M : Partition j)
    (ν : TeichTangent R.surface) (hh : jointProjection W hc = R.lift ν) :
    HasDerivAt (energy B W M)
      (functional (markedBaseMap B R hj hl ν) (higgsSquare P)).re 0 := by
  obtain ⟨u,hu⟩ := horizontal_primitive B W hc ν hh
  let m := markedBeltrami B R hj hl (baseRate W hc)
  have he : (baseRate W hc).tangent = ν := congrArg Prod.fst hh
  rw [← he, markedBaseMap_tangent, ← M.removeDivergence m (higgsSquare P) (primitiveTrace P H u)]
  apply M.germDeriv (area_smooth B W hc)
  intro i z hz
  rw [primitiveTrace_divergence C H _ u hu i z hz]
  exact area_deriv B W H hc h hj hl i z hz


open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral

/-- The central holomorphic Higgs field defines an actual solution in the
principal bundle presentation of the quadratic Hamiltonian. -/
def centralPair {G₀ Y : Type*} [TopologicalSpace G₀] [Group G₀] [IsTopologicalGroup G₀]
    [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G₀ L n} (Q : Principal g j Y)
    (P : HiggsData Q.adjoint) : FixedPair Q where
  phi := P.H.a
  form := by
    refine ⟨P.H.off,fun x => ⟨?_,fun i k hi hk => P.H.glue i k x hi hk⟩⟩
    intro i hi l
    have hp : DifferentiableOn ℂ (fun w => l (P.H.a i w)) (j.e i).target :=
      fun w hw => (P.H.hol i w hw l).differentiableWithinAt
    exact ((hp.analyticOnNhd (j.e i).open_target _ ((j.e i).map_source hi)).contDiffAt
      (n := ∞)).restrict_scalars ℝ
  hol x i hi := P.H.hol i _ ((j.e i).map_source hi)

omit [ConnectedSpace X] [IsSemisimple ℂ L] in
theorem class_hamiltonian {G₀ Y : Type*} [TopologicalSpace G₀] [Group G₀]
    [IsTopologicalGroup G₀] [TopologicalSpace Y] {n : ℕ} {g : GroupFrame G₀ L n}
    (Q : Principal g j Y) (P : HiggsData Q.adjoint) (μ : RealTangent j) :
    quarterIntegral μ (higgsSquare P) =
      phiMu Q μ (Quot.mk _ (reference (centralPair Q P))) := by
  have h : higgsSquare P = h2 (reference (centralPair Q P)) := Subtype.ext rfl
  rw [h]
  rfl

omit [ConnectedSpace X] [IsSemisimple ℂ L] in
theorem quarter_re (μ : RealTangent j) (d : quadratic j) :
    (functional μ d).re = 4 * (quarterIntegral μ d).re := by
  change _ = 4 * ((1/4:ℂ) * functional μ d).re
  simp only [Complex.mul_re]
  norm_num [Complex.div_re,Complex.div_im]
  ring

/- Stationary marked character implies horizontality, without a choice
of smooth simultaneous conjugators along the path. -/
omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem lift_of_constant [ConnectedSpace G] (hc : W.HitchinThrough R)
    (U : Set ℝ) (hu : U ∈ 𝓝 (0:ℝ))
    (hreg : ∀ γ : Path p p, ∀ t ∈ U, ContinuousAt (fun r => (F r).go γ) t ∧
      ContDiffAt ℝ ∞ (fun r => chartAt V ((F t).go γ) ((F r).go γ)) t)
    (hf : ∀ t ∈ U, markedCharacter p (F t) = markedCharacter p (F 0)) :
    jointProjection W hc = R.lift (baseRate W hc).tangent :=
  Prod.ext rfl (pathTangent_of_constant W.regular hu hreg hf)

/-- Lemma 6.28 on an actual smooth marked solution germ realizing the
horizontal tangent. The derivative and the L² pairing are computed
independently. Every choice of partition and every representative of
the Beltrami class give the same result. The last equality uses the
quarter integral of the central quadratic differential. -/
theorem markedHitchinFirstVariation (hc : W.HitchinThrough R) (h : Describes B W H)
    (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (ν : TeichTangent R.surface) (hh : jointProjection W hc = R.lift ν) :
    let μ := markedBaseMap B R hj hl ν
    classOf (markedBeltrami B R hj hl (baseRate W hc)) = μ ∧
    (∀ M N : Partition j, energy B W M 0 = energy B W N 0) ∧
    (∀ M : Partition j, HasDerivAt (energy B W M) (functional μ (higgsSquare P)).re 0) ∧
    ∀ (M N : Partition j) (m : BeltramiRep j), classOf m = μ →
      HasDerivAt (energy B W M) (2 * beltramiInner P N m) 0 ∧
      2 * beltramiInner P N m = 4 * (quarterIntegral μ (higgsSquare P)).re := by
  let μ := markedBaseMap B R hj hl ν
  have hd := differential B W H hc h hj hl
  refine ⟨?_,?_,fun M => hd M ν hh,?_⟩
  · have he : (baseRate W hc).tangent = ν := congrArg Prod.fst hh
    exact (markedBaseMap_tangent B R hj hl _).symm.trans (congrArg (markedBaseMap B R hj hl) he)
  · intro M N
    rw [at_center B W H hc h hj M, at_center B W H hc h hj N,
      M.higgs_integral_independent N P]
  · intro M N m hm
    have e : 2 * beltramiInner P N m = (functional μ (higgsSquare P)).re := by
      rw [inner_eq,hm]
      ring
    rw [e]
    exact ⟨hd M ν hh,quarter_re μ _⟩

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
