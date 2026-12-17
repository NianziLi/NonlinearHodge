import ComplexFiberBundle.Geometry.Energy.SemiharmonicEnergyComparison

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

/-!
Li–Sheng, Lemma 6.28, first variation on the marked infinitesimal
quotients. The differential below is constructed by the actual
fixed-reduction integral, independently of all solution germs. It also
differentiates the energy along every marked solution germ. An analytic
identification with the differential of a smooth function on a
finite-dimensional moduli chart is a separate problem.
-/

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral

variable [CompactSpace X] [T2Space X]

def infinitesimalEnergy (C : HitchinConnection P D) :
    BaseTangent j × FlatQuotient P →ₗ[ℝ] ℝ := (unique_differential C).exists.choose

theorem infinitesimalEnergy_eq (C : HitchinConnection P D) (M : Partition j) :
    infinitesimalEnergy C = productDifferential C M :=
  (unique_differential C).unique (unique_differential C).exists.choose_spec
    (fun N m a => FixedEnergy.differential C N M a m)

theorem trial_energy (C : HitchinConnection P D) (M : Partition j)
    (m : BeltramiRep j) (a : OneForm J) :
    HasDerivAt (FixedEnergy.energy P M a m)
      (infinitesimalEnergy C (baseEquiv j (classOf m),(exactForms P).mkQ a)) 0 :=
  (unique_differential C).exists.choose_spec M m a

theorem representative_energy (C : HitchinConnection P D) (M : Partition j)
    (w : semiharmonicTriples P) :
    HasDerivAt (fun t => BeltramiEnergy.chartEnergy P M
      (BeltramiEnergy.coefficient w t) (BeltramiEnergy.curve w t))
      (infinitesimalEnergy C (tangentProjection C (tangentClass C w),
        (exactForms P).mkQ (velocity w))) 0 := by
  rw [infinitesimalEnergy_eq C M,productDifferential_class]
  exact (BeltramiEnergy.ambient_deformation C w).2.2.2.2 M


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

/-- If an actual marked germ is available, the same covector computes
its derivative, including both the horizontal and the vertical terms. -/
theorem solution_energy [ConnectedSpace X] [IsSemisimple ℂ L]
    {F : ℝ → Transport X G} (B : Frames V A (F 0) (ofHitchin C))
    (W : HiggsCurve V A F) {R : ReducedSurface V A (F 0) K} (H : MetricJet.Germ P)
    (hc : W.HitchinThrough R) (h : Describes B W H)
    (hj : CenterCompatible B R) (hl : InverseChartsSmooth B) (M : Partition j) :
    ∃! u : BaseTangent j × FlatQuotient P,
      Reads B R hj hl (jointProjection W hc) u ∧
      HasDerivAt (energy B W M) (infinitesimalEnergy C u) 0 := by
  rw [infinitesimalEnergy_eq C M]
  refine ⟨_,⟨reads_solution B W hc hj hl,solution_differential B W H hc h hj hl M⟩,?_⟩
  exact fun _ h' => reads_unique B R hj hl h'.1 (reads_solution B W hc hj hl)

/-- The formula for the real isomonodromic lift in the marked tangent
product, including its pullback to each semiharmonic presentation.
Neither a family of solutions nor a semiharmonic presentation of the
lift is required for the product assertion. -/
theorem firstVariationOnMarkedTangents [ConnectedSpace X]
    {U : Transport X G} (B : Frames V A U (ofHitchin C))
    (R : ReducedSurface V A U K) (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (ν : TeichTangent R.surface) :
    let ξ := markedBaseMap B R hj hl ν
    let y : BaseTangent j × FlatQuotient P := (baseEquiv j ξ,0)
    Reads B R hj hl (R.lift ν) y ∧
    (∀ u, Reads B R hj hl (R.lift ν) u → u = y) ∧
    (∀ (M N : Partition j) (m : BeltramiRep j), classOf m = ξ →
      HasDerivAt (FixedEnergy.energy P M 0 m) (infinitesimalEnergy C y) 0 ∧
      infinitesimalEnergy C y = 2 * beltramiInner P N m ∧
      2 * beltramiInner P N m = 4 * (quarterIntegral ξ (higgsSquare P)).re) ∧
    ∀ x : SemiharmonicTangent C, IsomonodromicLift B ν x →
      forgetCurve C x = ξ ∧ ∀ (M : Partition j) (w : semiharmonicTriples P),
        tangentClass C w = x →
        quotientSlope C M x = infinitesimalEnergy C y ∧
        HasDerivAt (fun t => BeltramiEnergy.chartEnergy P M
          (BeltramiEnergy.coefficient w t) (BeltramiEnergy.curve w t))
          (infinitesimalEnergy C y) 0 := by
  let ξ := markedBaseMap B R hj hl ν
  let y : BaseTangent j × FlatQuotient P := (baseEquiv j ξ,0)
  have h := reads_horizontal B R hj hl ν
  refine ⟨h,fun _ hu => reads_unique B R hj hl hu h,?_,?_⟩
  · intro M N m hm
    have he : infinitesimalEnergy C y = (functional ξ (higgsSquare P)).re := by
      rw [infinitesimalEnergy_eq C M]
      exact productDifferential_horizontal C M ξ
    have hi : 2 * beltramiInner P N m = (functional ξ (higgsSquare P)).re := by
      rw [inner_eq,hm]
      dsimp only [ξ]
      ring
    refine ⟨?_,he.trans hi.symm,hi.trans (quarter_re ξ _)⟩
    have ht := trial_energy C M m 0
    rw [hm,map_zero] at ht
    exact ht
  · intro x hx
    refine ⟨horizontal_base B hj hl ν x hx,?_⟩
    intro M w hw
    have hq : quotientSlope C M x = infinitesimalEnergy C y := by
      rw [infinitesimalEnergy_eq C M]
      exact quotient_horizontal B hj hl ν x hx M M
    refine ⟨hq,?_⟩
    have hr := (BeltramiEnergy.ambient_deformation C w).2.2.2.2 M
    rw [hw,hq] at hr
    exact hr

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
