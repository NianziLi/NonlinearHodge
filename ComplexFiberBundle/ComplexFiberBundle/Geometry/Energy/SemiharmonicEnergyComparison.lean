import ComplexFiberBundle.Geometry.Energy.FixedReductionEnergyDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic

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

/-- Every abstract product direction admits a representative in both
tables, including the parts not known to come from nonlinear solutions. -/
theorem coordinates_onto (P : HiggsData J) (y : BaseTangent j × FlatQuotient P) :
    ∃ (m : BeltramiRep j) (a : OneForm J), (baseEquiv j (classOf m),(exactForms P).mkQ a) = y := by
  obtain ⟨x,b⟩ := y
  obtain ⟨u,rfl⟩ := (baseEquiv j).surjective x
  obtain ⟨a,rfl⟩ := (exactForms P).mkQ_surjective b
  exact Quot.inductionOn u (fun m => ⟨m,a,rfl⟩)

/-- The fixed reduction tests determine a unique covector on the product
of the full two quotients. It restricts to any infinitesimal flat locus. -/
theorem unique_differential [CompactSpace X] [T2Space X] (C : HitchinConnection P D) :
    ∃! d : BaseTangent j × FlatQuotient P →ₗ[ℝ] ℝ,
      ∀ (M : Partition j) (m : BeltramiRep j) (a : OneForm J),
        HasDerivAt (FixedEnergy.energy P M a m)
          (d (baseEquiv j (classOf m),(exactForms P).mkQ a)) 0 := by
  obtain ⟨N⟩ := partition_exists j
  refine ⟨productDifferential C N,fun M m a => FixedEnergy.differential C M N a m,?_⟩
  intro d hd
  apply LinearMap.ext
  intro y
  obtain ⟨m,a,rfl⟩ := coordinates_onto P y
  exact (hd N m a).unique (FixedEnergy.differential C N N a m)

/-- A differentiable function touching this trial energy from below at
the central conformal structure has the same derivative. This criterion
does not prove minimizing properties for the harmonic reductions. -/
theorem touching_trial [T2Space X] [CompactSpace X] (C : HitchinConnection P D)
    (M N : Partition j) (m : BeltramiRep j) (a : OneForm J)
    (f : ℝ → ℝ) (hd : DifferentiableAt ℝ f 0)
    (h0 : f 0 = FixedEnergy.energy P M a m 0)
    (hle : ∀ᶠ t in 𝓝 (0:ℝ), f t ≤ FixedEnergy.energy P M a m t) :
    HasDerivAt f (productDifferential C N (baseEquiv j (classOf m),(exactForms P).mkQ a)) 0 := by
  have hm : IsLocalMin (FixedEnergy.energy P M a m - f) 0 := by
    filter_upwards [hle] with t ht
    simp only [Pi.sub_apply,h0,sub_self]
    exact sub_nonneg.mpr ht
  have hz := hm.hasDerivAt_eq_zero ((FixedEnergy.differential C M N a m).sub hd.hasDerivAt)
  rw [sub_eq_zero] at hz
  exact hz.symm ▸ hd.hasDerivAt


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

variable {U : Transport X G} (B : Frames V A U (ofHitchin C))
  {R : ReducedSurface V A U K}

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
theorem representative_base (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    {T : JointTriple R} {w : semiharmonicTriples P} (ht : SameTensors B T w) :
    classOf (curvePart w) = markedBaseMap B R hj hl T.nu.tangent := by
  rw [markedBaseMap_tangent]
  let Z : TangentField j := {
    v := fun _ _ => 0
    smooth := fun _ _ _ => contDiffAt_const
    law := fun _ _ _ _ _ => by simp }
  apply Quot.sound
  refine ⟨Z,fun i z hz => ?_⟩
  have h₁ := (ht i z hz).2.1 1
  have h₂ := markedBeltrami_apply B R hj hl T.nu i z hz 1
  rw [map_one (starRingEnd ℂ),mul_one] at h₁ h₂
  let g := fun v => j.e i (A.point (B.chart i) v)
  have hh : g ∘ B.coord i =ᶠ[𝓝 z] id := by
    filter_upwards [(j.e i).open_target.mem_nhds hz] with u hu
    have he : A.point (B.chart i) (B.coord i u) = (j.e i).symm u :=
      (A.chart (B.chart i)).left_inv (B.sub i _ ((j.e i).map_target hu))
    exact (congrArg (j.e i) he).trans ((j.e i).right_inv hu)
  have hc := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((hl i z hz).differentiableAt (by simp))
    ((B.smooth i z hz).differentiableAt (by simp)),fderiv_id] at hc
  have hi : Function.Injective (fderiv ℝ (B.coord i) z) :=
    Function.LeftInverse.injective (g := fderiv ℝ g (B.coord i z)) (fun v => DFunLike.congr_fun hc v)
  rw [hi (h₂.symm.trans h₁)]
  simp [exactRep,Z,delBar]

theorem horizontal_base (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (ν : TeichTangent R.surface) (x : SemiharmonicTangent C) (hx : IsomonodromicLift B ν x) :
    forgetCurve C x = markedBaseMap B R hj hl ν := by
  obtain ⟨T,w,a,rfl,ht,_,hp⟩ := hx
  have he : T.nu.tangent = ν := ((projectsTo_lift_iff T a ν).mp hp).1
  rw [forgetCurve_class,representative_base B hj hl ht,he]

theorem quotient_horizontal [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (ν : TeichTangent R.surface) (x : SemiharmonicTangent C) (hx : IsomonodromicLift B ν x)
    (M N : Partition j) :
    quotientSlope C M x =
      productDifferential C N (baseEquiv j (markedBaseMap B R hj hl ν),0) := by
  obtain ⟨w,rfl⟩ := tangentClass_surjective C x
  have he := semiharmonicLiftFlatClass B ν _ w hx rfl _ (fixed_first w)
  rw [← productDifferential_class,he,tangentProjection_comparison,horizontal_base B hj hl ν _ hx,
    productDifferential_independent C M N]

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
