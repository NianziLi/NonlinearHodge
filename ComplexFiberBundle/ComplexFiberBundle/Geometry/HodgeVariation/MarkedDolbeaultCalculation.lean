import ComplexFiberBundle.Geometry.HodgeVariation.HarmonicConjugateHiggs
import ComplexFiberBundle.Geometry.HodgeVariation.JointLiftRotationCriterion

/-!
Work directly in the quotient of semiharmonic triples by principal
pullbacks. The base consists of Beltrami classes. The split complexification
and the quotient defining the Dolbeault operator are those of Lemma 6.22.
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
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation
namespace ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D₀ : PrincipalJet J}


open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.VariationNonabelianHodgeStructure.LiftComparison
open NzLean.VariationNonabelianHodgeStructure.JointLiftRotationCriterion
variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {D : Transport X G} {K : CompactForm V G}
  {C : HitchinConnection P D₀} (B : Frames V A D (ofHitchin C))
  {R : ReducedSurface V A D K}


/-- On a real vector the complexified connection agrees with the real
marked lift. This uses the actual character and base derivatives. -/
def MarkedSplitting (R : ReducedSurface V A D K)
    (s : RightInverse (projection (tangentProjection C))) : Prop :=
  ∀ v : BaseTangent j, ∃ (u : SemiharmonicTangent C) (ν : TeichTangent R.surface),
    s.val (realVector v) = realVector u ∧ IsomonodromicLift B ν u

theorem base_i (μ : BeltramiRep j) :
    baseEquiv j (classOf (scaleBeltrami I μ)) = I • baseEquiv j (classOf μ) :=
  (baseChanges j).mkQ.map_smul I (baseForm μ)

theorem represented_base (v : BaseTangent j) :
    ∃ μ : BeltramiRep j, baseEquiv j (classOf μ) = v := by
  obtain ⟨ξ,rfl⟩ := (baseEquiv j).surjective v
  exact Quot.inductionOn ξ (fun μ => ⟨μ,rfl⟩)

theorem real_projection (s : RightInverse (projection (tangentProjection C)))
    {v : BaseTangent j} {u : SemiharmonicTangent C}
    (e : s.val (realVector v) = realVector u) : tangentProjection C u = v := by
  have h := s.property (realVector v)
  rw [e] at h
  exact congrArg Prod.fst h

/-- Direct evaluation of the complexified lift on a (0,1)-vector.
This works on the unnormed deformation quotient. -/
theorem splitting_value (s : RightInverse (projection (tangentProjection C)))
    {v : BaseTangent j} {u w : SemiharmonicTangent C}
    (hu : s.val (realVector v) = realVector u)
    (hw : s.val (realVector (I • v)) = realVector w) :
    ((dbarPart s).val - (canonicalDolbeault (tangentProjection C)).val) (toConj v) =
      ((2:ℝ)⁻¹ • (u + I • w),0) := by
  have h : s.val (0,toConj v) = (2:ℂ)⁻¹ • (realVector u + I • realVector w) := by
    rw [← vector01 v,map_smul,map_add,map_smul,hu,hw]
  apply Prod.ext
  · change (s.val (0, toConj v)).1 - 0 = _
    rw [sub_zero,h]
    change (2:ℂ)⁻¹ • (u + I • w) = (↑((2:ℝ)⁻¹):ℂ) • (u + I • w)
    rw [Complex.ofReal_inv,Complex.ofReal_ofNat]
  · change ((dbarPart s).val (toConj v)).2 - toConj v = 0
    rw [(dbarPart s).property.2,sub_self]

/-- The chart-free class identities, including the Betti rotation on
the harmonic representative used by the geometric comparison. -/
def RotationIdentity (C : HitchinConnection P D₀) (ξ : RealTangent j)
    (U : SemiharmonicTangent C) : Prop :=
  (∃ h : HasHarmonicTheta P ξ,
    sliceCoordinates C U = fiberMap P (conjugateTheta P ξ h)) ∧
  ∃ a : HarmonicClass P, sliceCoordinates C U = fiberMap P (dolClass P a) ∧
    dolClass P (JA a) = verticalB P (thetaAt P ξ)

theorem represented_rotation [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (μ : BeltramiRep j) (u v : SemiharmonicTangent C)
    (ν₁ ν₂ : TeichTangent R.surface)
    (hu : IsomonodromicLift B ν₁ u) (hv : IsomonodromicLift B ν₂ v)
    (hu' : ∃ (b : Bar J) (p : Hol J) (h : Semiharmonic P μ b p),
      tangentClass C (representative h) = u)
    (hv' : ∃ (b : Bar J) (p : Hol J) (h : Semiharmonic P (scaleBeltrami I μ) b p),
      tangentClass C (representative h) = v) :
    RotationIdentity C (classOf μ) ((2:ℝ)⁻¹ • (u + I • v)) := by
  obtain ⟨b₁,p₁,h₁,rfl⟩ := hu'
  obtain ⟨b₂,p₂,h₂,rfl⟩ := hv'
  refine ⟨average_twist B μ b₁ b₂ p₁ p₂ h₁ h₂ ν₁ ν₂ hu hv,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a,he,_,ha⟩ :=
    pairedLiftExactCorrection B μ b₁ b₂ p₁ p₂ h₁ h₂ ν₁ ν₂ hu hv
  have ht : tangentClass C (totalComplex P (representative h₂)) =
      I • tangentClass C (representative h₂) := (tangentClass C).map_smul I _
  rw [ht] at he
  exact ⟨ofPair a,(tangentCoordinates C).symm.injective he.symm,ha⟩

/-- Include both slots into the joint first-order quotient. This is
faithful, including on vertical vectors. -/
def recordClass (C : HitchinConnection P D₀) :
    QuotientModel (SemiharmonicTangent C) (BaseTangent j) →ₗ[ℂ]
      QuotientModel (JointTangent P) (BaseTangent j) :=
  (sliceCoordinates C).prodMap LinearMap.id

theorem recordClass_injective (C : HitchinConnection P D₀) :
    Function.Injective (recordClass C) := by
  intro x y h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (sliceCoordinates_injective C (congrArg Prod.fst h)) h₂

/-- The coefficient in the conjugate base argument, formed using the
Higgs class and the complex structure of the Betti comparison alone. -/
def twistValue (P : HiggsData J) (h : ∀ ξ : RealTangent j, HasHarmonicTheta P ξ)
    (z : Conj (BaseTangent j)) : QuotientModel (JointTangent P) (BaseTangent j) :=
  (fiberMap P (conjugateTheta P ((baseEquiv j).symm (ofConj z)) (h _)), 0)

end ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
end
