import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCTW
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



open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber

/-- Linearized curvature zero, before dividing by exact forms. -/
def closedForms (P : HiggsData J) : Submodule ℂ (OneForm J) where
  carrier := {b | FlatAtFirstOrder P b}
  zero_mem' := by
    intro i z _
    have hc : ChernAt P i (fun _ => (0:L)) z 0 := by
      unfold ChernAt
      simp only [map_zero]
      exact DbarAt.zero z
    refine ⟨0,0,hc,DbarAt.zero z,?_⟩
    change (0:L) - 0 + ⁅higgsPart P i z,(0:L)⁆ - ⁅adjointPart P i z,(0:L)⁆ = 0
    simp only [lie_zero,sub_zero,add_zero]
  add_mem' := by
    intro a b ha hb i z hz
    obtain ⟨u,v,h₁,h₂,h₃⟩ := ha i z hz
    obtain ⟨u',v',h₁',h₂',h₃'⟩ := hb i z hz
    refine ⟨_,_,chernPlus h₁ h₁',DbarAt.add h₂ h₂',?_⟩
    change u + u' - (v + v') + ⁅higgsPart P i z,a.1.val i z + b.1.val i z⁆ -
      ⁅adjointPart P i z,a.2.val i z + b.2.val i z⁆ = 0
    rw [lie_add,lie_add]
    rw [sub_eq_iff_eq_add',add_zero] at h₃ h₃'
    rw [sub_eq_iff_eq_add',add_zero,← h₃,← h₃']
    abel
  smul_mem' := by
    intro c b hb i z hz
    obtain ⟨u,v,h₁,h₂,h₃⟩ := hb i z hz
    refine ⟨_,_,ChernAt.scale h₁ c,DbarAt.scale h₂ c,?_⟩
    change c • u - c • v + ⁅higgsPart P i z,c • b.1.val i z⁆ - ⁅adjointPart P i z,c • b.2.val i z⁆ = 0
    rw [lie_smul,lie_smul,← smul_sub,← smul_add,← smul_sub,h₃,smul_zero]

/-- Only classes with closed representatives are actual character tangents. -/
def characterTangent (P : HiggsData J) : Submodule ℂ (FlatQuotient P) :=
  (closedForms P).map (exactForms P).mkQ

def closedClass (b : OneForm J) (hb : FlatAtFirstOrder P b) : characterTangent P :=
  ⟨(exactForms P).mkQ b,b,hb,rfl⟩

/-- CTW Lemma 3.8. In a moving complex structure the two components of
the Higgs derivative are ψ and (Φ ∘ μ)/(2i). -/
def configurationForm (w : semiharmonicTriples P) : OneForm J :=
  (higgsFactor • w.val.2.1 +
      higgsFactor • (moving P (curvePart w) - barStar P w.val.2.2),
    higgsFactor • holStar P w.val.2.1 +
      higgsFactor • (w.val.2.2 - holStar P (moving P (curvePart w))))

theorem configurationForm_eq (w : semiharmonicTriples P) :
    configurationForm w = velocity w := by
  unfold configurationForm velocity
  simp only [smul_sub,smul_add,Prod.mk.injEq]
  constructor <;> abel

def configurationRate (w : semiharmonicTriples P) : characterTangent P :=
  closedClass (configurationForm w) (by rw [configurationForm_eq]; exact velocityFlat w)

variable {Y W : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  (M : HitchinConnection P D) (θ : Y ≃ₗ[ℂ] SemiharmonicTangent M)
  (χ : Y → W) (y : Y) (ν : characterTangent (oppositeData P) ≃ₗ[ℂ] W)

/-- One representative tangent to the normalized slice for each direction.
The marked map χ is in complex character coordinates with differential ν
on the de Rham quotient. -/
def SliceRates : Prop :=
  ∀ v : Y, ∃ w : semiharmonicTriples P, tangentClass M w = θ v ∧
    HasDerivAt (fun t : ℝ => χ (y + t • v)) (ν (configurationRate (oppositeTriple w))) 0

variable [T2Space X] [CompactSpace X]

theorem slice_rates_derivative
    (hd : DifferentiableAt ℝ χ y) (h : SliceRates M θ χ y ν)
    (w : semiharmonicTriples P) :
    fderiv ℝ χ y (θ.symm (tangentClass M w)) =
      ν (closedClass _ (velocityFlat (oppositeTriple w))) := by
  let v := θ.symm (tangentClass M w)
  obtain ⟨w',hw',h'⟩ := h v
  have e : tangentClass M w' = tangentClass M w :=
    hw'.trans (θ.apply_symm_apply _)
  have ec : configurationRate (oppositeTriple w') =
      closedClass _ (velocityFlat (oppositeTriple w)) := by
    apply Subtype.ext
    change (exactForms (oppositeData P)).mkQ (configurationForm (oppositeTriple w')) =
      (exactForms (oppositeData P)).mkQ (velocity (oppositeTriple w))
    rw [configurationForm_eq,← signed_variation M w',e,signed_variation M w]
  have hv : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hχ : HasFDerivAt χ (fderiv ℝ χ y) (y + (0:ℝ) • v) := by
    rw [zero_smul,add_zero]
    exact hd.hasFDerivAt
  exact ((hχ.comp_hasDerivAt 0 hv).unique h').trans (congrArg ν ec)

theorem slice_rates (hd : DifferentiableAt ℝ χ y) (h : SliceRates M θ χ y ν) :
    SliceCorrection M θ χ y ∧
      ∀ u : V P, fderiv ℝ χ y (θ.symm (intoKernel M (A P u)).val) =
        I • fderiv ℝ χ y (θ.symm (intoKernel M u).val) := by
  constructor
  · intro w hw
    rw [slice_rates_derivative M θ χ y ν hd h] at hw
    have hc := ν.injective (hw.trans (map_zero ν).symm)
    have he : (exactForms (oppositeData P)).mkQ (velocity (oppositeTriple w)) = 0 :=
      congrArg Subtype.val hc
    obtain ⟨ζ,hζ,hp⟩ := hermitian_of_exact (oppositeTriple w) he
    exact ⟨ζ,fun i z hz => ⟨hζ i z,hp i z hz⟩⟩
  · intro u
    obtain ⟨w,hw,he⟩ := signed_rate_velocity M u
    obtain ⟨v,hv,hf⟩ := signed_rate_velocity M (A P u)
    rw [← hw,← hv,slice_rates_derivative M θ χ y ν hd h,
      slice_rates_derivative M θ χ y ν hd h,← map_smul]
    apply congrArg ν
    apply Subtype.ext
    change (exactForms (oppositeData P)).mkQ (velocity (oppositeTriple v)) =
      I • (exactForms (oppositeData P)).mkQ (velocity (oppositeTriple w))
    rw [← he,← hf]
    exact (signed_rotation M u).2

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end
