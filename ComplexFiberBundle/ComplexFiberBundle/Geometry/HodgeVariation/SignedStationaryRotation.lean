import ComplexFiberBundle.Geometry.HodgeVariation.HitchinSignedGenerators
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

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}


/-- Compact conjugation on one-forms, ordered by the (0,1) and
(1,0) components. -/
def conjugateForm (P : HiggsData J) (a : OneForm J) : OneForm J :=
  (-barStar P a.2,-holStar P a.1)

theorem conjugate_involution (P : HiggsData J) (a : OneForm J) :
    conjugateForm P (conjugateForm P a) = a := by
  apply form_ext
  intro i z _
  change -P.dag i z (-P.dag i z (a.1.val i z)) = a.1.val i z ∧
    -P.dag i z (-P.dag i z (a.2.val i z)) = a.2.val i z
  simp only [map_neg,dag_square,neg_neg,and_self]

def compactFormEquiv (P : HiggsData J) : OneForm J ≃ₗ⋆[ℂ] OneForm J where
  toFun := conjugateForm P
  invFun := conjugateForm P
  left_inv := conjugate_involution P
  right_inv := conjugate_involution P
  map_add' a b := by
    apply form_ext
    intro i z _
    change -P.dag i z (a.2.val i z + b.2.val i z) =
        -P.dag i z (a.2.val i z) + -P.dag i z (b.2.val i z) ∧
      -P.dag i z (a.1.val i z + b.1.val i z) =
        -P.dag i z (a.1.val i z) + -P.dag i z (b.1.val i z)
    simp only [map_add,neg_add,and_self]
  map_smul' c a := by
    apply form_ext
    intro i z _
    change -P.dag i z (c • a.2.val i z) =
        (starRingEnd ℂ) c • -P.dag i z (a.2.val i z) ∧
      -P.dag i z (c • a.1.val i z) =
        (starRingEnd ℂ) c • -P.dag i z (a.1.val i z)
    simp only [map_smulₛₗ,smul_neg,and_self]

omit [FiniteDimensional ℂ L] in
private theorem negative_bar {f : ℂ → L} {z : ℂ} {a : L} :
    DbarAt (fun w => -f w) z (-a) ↔ DbarAt f z a := by
  constructor <;> intro h <;> simpa only [neg_one_smul,neg_neg] using DbarAt.scale h (-1)

theorem compact_derivative (P : HiggsData J) (s : Sec J) (a : OneForm J) :
    Derivative (oppositeData P) (-adjSec P s) (conjugateForm P a) ↔
      Derivative P s a := by
  unfold Derivative
  apply forall_congr'
  intro i
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  rw [and_comm]
  apply and_congr
  · rw [higgs_negative]
    change DbarAt (fun w => P.dag i w (-P.dag i w (s.val i w))) z
        (P.dag i z (-P.dag i z (a.1.val i z) -
          ⁅-higgsPart P i z,-P.dag i z (s.val i z)⁆)) ↔ _
    have he : ⁅s.val i z,adjointPart P i z⁆ = -⁅adjointPart P i z,s.val i z⁆ :=
      (lie_skew _ _).symm
    unfold adjointPart at he ⊢
    simp only [map_sub,map_neg,neg_lie,lie_neg,neg_neg,dag_bracket P i z hz,dag_square,he]
    rw [← negative_bar (f := s.val i)]
    abel_nf
  · rw [dagger_negative]
    change DbarAt (fun w => -P.dag i w (s.val i w)) z
        (-P.dag i z (a.2.val i z) - ⁅-adjointPart P i z,-P.dag i z (s.val i z)⁆) ↔ _
    have he : ⁅P.dag i z (s.val i z),adjointPart P i z⁆ =
        -⁅adjointPart P i z,P.dag i z (s.val i z)⁆ := (lie_skew _ _).symm
    unfold ChernAt
    unfold adjointPart at he ⊢
    simp only [map_sub,neg_lie,lie_neg,neg_neg,dag_bracket P i z hz,he]
    rw [← negative_bar (f := fun w => P.dag i w (s.val i w))]
    abel_nf

theorem compact_exact (P : HiggsData J) :
    (exactForms P).map (compactFormEquiv P).toLinearMap = exactForms (oppositeData P) := by
  apply le_antisymm
  · rintro _ ⟨a,⟨s,hs⟩,rfl⟩
    exact ⟨-adjSec P s,(compact_derivative P s a).mpr hs⟩
  · rintro a ⟨s,hs⟩
    have he : -adjSec P (-adjSec P s) = s := by
      apply Subtype.ext
      funext i z
      change -P.dag i z (-P.dag i z (s.val i z)) = _
      rw [map_neg,neg_neg,dag_square]
    refine ⟨conjugateForm P a,⟨-adjSec P s,?_⟩,conjugate_involution P a⟩
    rw [← compact_derivative P,he,conjugate_involution]
    exact hs

/-- Compact conjugation descends to the quotient by genuine covariant
derivatives on either connection. -/
def compactTangent (P : HiggsData J) :
    FlatQuotient P ≃ₗ⋆[ℂ] FlatQuotient (oppositeData P) :=
  Submodule.Quotient.equiv _ _ (compactFormEquiv P) (compact_exact P)

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end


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

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}

open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison

/-- On a vertical harmonic pair, compact conjugation is precisely the
derivative of the comparison at the opposite Higgs field. -/
theorem compact_vertical (P : HiggsData J) (u : V P) :
    conjugateForm P (verticalRate P u) = signedRate P u := by
  apply form_ext
  intro i z _
  change -P.dag i z (higgsFactor • (u.val.2 i z + P.dag i z (u.val.1 i z))) =
      higgsFactor • ((flipV P u).val.1 i z - P.dag i z ((flipV P u).val.2 i z)) ∧
    -P.dag i z (higgsFactor • (u.val.1 i z - P.dag i z (u.val.2 i z))) =
      higgsFactor • ((flipV P u).val.2 i z + P.dag i z ((flipV P u).val.1 i z))
  rw [(flipV_eq u i z).1,(flipV_eq u i z).2]
  simp only [map_smulₛₗ,starFactor,neg_smul,map_add,map_sub,map_neg,neg_neg,dag_square,
    sub_neg_eq_add]
  constructor <;> congr 1 <;> abel

/-- The linearized character class at the negative normalization
on an arbitrary joint tangent, including moving curves. -/
def signedClass (M : HitchinConnection P D) (x : SemiharmonicTangent M) :=
  compactTangent P ((exactForms P).mkQ (velocity ((tangentClass_surjective M x).choose)))

variable [T2Space X] [CompactSpace X]

theorem signedClass_rep (M : HitchinConnection P D) (v : semiharmonicTriples P) :
    signedClass M (tangentClass M v) =
      (exactForms (oppositeData P)).mkQ (conjugateForm P (velocity v)) := by
  unfold signedClass
  rw [descent M _ v ((tangentClass_surjective M (tangentClass M v)).choose_spec)]
  rfl

theorem stationary_iff (M : HitchinConnection P D) (x : SemiharmonicTangent M)
    (v : semiharmonicTriples P) (hv : tangentClass M v = x) :
    signedClass M x = 0 ↔ (exactForms P).mkQ (velocity v) = 0 := by
  subst x
  unfold signedClass
  rw [descent M _ v ((tangentClass_surjective M (tangentClass M v)).choose_spec)]
  exact (compactTangent P).map_eq_zero_iff

open NzLean.VariationNonabelianHodgeStructure.LiftComparison
open NzLean.VariationNonabelianHodgeStructure.JointLiftRotationCriterion

/-- The (0,1) part of a lift with stationary signed character class
is the conjugate Higgs action. No prior lift in a parallel-frame model
is needed to compute it. -/
theorem signed_stationary_rotation (M : HitchinConnection P D) (b : BaseTangent j)
    (x y : SemiharmonicTangent M) (px : tangentProjection M x = b)
    (py : tangentProjection M y = I • b)
    (hx : signedClass M x = 0) (hy : signedClass M y = 0) :
    RotationIdentity M ((baseEquiv j).symm b) ((2 : ℝ)⁻¹ • (x + I • y)) := by
  obtain ⟨μ,rfl⟩ := represented_base b
  rw [Equiv.symm_apply_apply]
  have ex : forgetCurve M x = classOf μ := by
    apply (baseEquiv j).injective
    rw [← tangentProjection_comparison]
    exact px
  have ey : forgetCurve M y = classOf (scaleBeltrami I μ) := by
    apply (baseEquiv j).injective
    rw [← tangentProjection_comparison,base_i]
    exact py
  obtain ⟨b₁,p₁,h₁,rfl⟩ := prescribedBeltrami M x μ ex
  obtain ⟨b₂,p₂,h₂,rfl⟩ := prescribedBeltrami M y _ ey
  obtain ⟨s,_,hs⟩ := hermitian_of_exact (representative h₁)
    ((stationary_iff M _ _ rfl).mp hx)
  obtain ⟨t,_,ht⟩ := hermitian_of_exact (representative h₂)
    ((stationary_iff M _ _ rfl).mp hy)
  obtain ⟨_,_,_,_,_,hp,a,ha,_,hi,_,⟨r,hr,he⟩,_,_,hf⟩ :=
    rotatedVerticalLift P M μ b₁ b₂ p₁ p₂ h₁ h₂
  have er : r.val = rotationCoefficients P b₁ b₂ p₁ p₂ := by
    rw [hr,hf]
    simp only [rotationCoefficients,Complex.ofReal_inv,Complex.ofReal_ofNat]
  have hq := correction_class P μ r _ (correction_formula P μ b₁ b₂ p₁ p₂ h₁ h₂ s t hs ht r er)
  obtain ⟨h,hc⟩ := undo_rotation P (classOf μ) _ _ hp a ha r hr hq
  have hy' : tangentClass M (totalComplex P (representative h₂)) =
      I • tangentClass M (representative h₂) := (tangentClass M).map_smul I _
  rw [hy'] at hi
  have eq := (tangentCoordinates M).symm.injective hi.symm
  refine ⟨⟨h,?_⟩,ofPair a,eq,he.trans hq⟩
  rw [hc]
  exact eq

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end
