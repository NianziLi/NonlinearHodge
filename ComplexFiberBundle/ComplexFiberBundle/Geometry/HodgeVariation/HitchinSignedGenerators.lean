import ComplexFiberBundle.Geometry.HodgeVariation.SignedHitchinComparison
import ComplexFiberBundle.Geometry.Energy.JointProduct
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsScalarNormalization
import ComplexFiberBundle.Geometry.HodgeVariation.HitchinChernFrameTransfer

noncomputable section
open Complex LieAlgebra Filter
open scoped Manifold ContDiff Topology ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.RawHodgeComparison
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G] [T2Space G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {g : ComplexLieChart e} {K : Subgroup G}


/-- Coordinates in the compact frame. The compatibility check is
only on velocities of real curves in the compact subgroup. -/
def compactFrame (P : HiggsData J) (f : Coord d ≃ₗ[ℂ] L) (i : ι) (z : ℂ) :
    Coord d ≃ₗ[ℂ] L := f.trans (P.reduction.frame i z)

variable (σ : Cartan g K) (f : Coord d ≃ₗ[ℂ] L)
  (hk : ∀ w, Cartan.real g K w → P.reduction.cartan (f w) = f w)

include hk in
theorem compact_adjoint (i : ι) (z : ℂ) (w : Coord d) :
    compactFrame P f i z (σ.adjoint w) = P.dag i z (compactFrame P f i z w) := by
  obtain ⟨hx,hy,hw⟩ := σ.parts_spec w
  rw [hw,σ.adjoint_apply hx hy]
  change P.reduction.frame i z _ = P.reduction.adj i z (P.reduction.frame i z _)
  rw [CompactReduction.adj,LinearEquiv.symm_apply_apply]
  simp only [map_add,map_neg,map_smul,map_smulₛₗ,conj_I,neg_smul,
    neg_add,neg_neg]
  erw [hk _ hx,hk _ hy]
  rfl

/-- Relative form in the opposite flat comparison at λ=1, applied
to a real coordinate tangent v. -/
def evaluated (c : HitchinConnection P D) (i : ι) (z v : ℂ) :=
  conj v • (sectionConnection c 1 i z).1 + v • (sectionConnection c 1 i z).2

theorem evaluated_eq (c : HitchinConnection P D) (i : ι) (z v : ℂ) :
    evaluated c i z v = v • c.A i z -
      (v • higgsPart P i z + conj v • adjointPart P i z) := by
  simp only [evaluated,sectionConnection,addBar,addHol,ofReal_one,inv_one,neg_smul,one_smul,
    smul_neg,smul_add]
  abel

theorem center_eq (c : HitchinConnection P D) (i : ι) (z v : ℂ) :
    centerForm (ofHitchin c) i z v = v • c.A i z +
      (v • higgsPart P i z + conj v • adjointPart P i z) := by
  simp only [centerForm,ofHitchin,smul_add]
  abel

include hk in
theorem translated_generator (i : ι) (z v : ℂ) (w : Coord d)
    (hw : compactFrame P f i z w = v • P.H.a i z) :
    compactFrame P f i z (σ.generator w) =
      v • higgsPart P i z + conj v • adjointPart P i z := by
  have h : compactFrame P f i z (higgsFactor • w) = v • higgsPart P i z := by
    rw [map_smul,hw,higgsPart,smul_comm]
  rw [Cartan.generator,map_smul,map_sub,compact_adjoint σ f hk]
  rw [adjointPart,← map_smulₛₗ (P.dag i z) v,← h,map_smul,map_smulₛₗ,factor_conj,
    neg_smul,smul_sub,sub_eq_add_neg]

include hk in
theorem signed_generators (c : HitchinConnection P D) (i : ι) (z v : ℂ)
    (w : Coord d) (hw : compactFrame P f i z w = v • P.H.a i z) :
    centerForm (ofHitchin c) i z v = v • c.A i z + compactFrame P f i z (σ.generator w) ∧
    evaluated c i z v = v • c.A i z + compactFrame P f i z (-σ.generator w) := by
  rw [center_eq,evaluated_eq,map_neg,translated_generator σ f hk i z v w hw,sub_eq_add_neg]
  exact ⟨rfl,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
end

noncomputable section
open Complex LieAlgebra Filter
open scoped Manifold ContDiff Topology ComplexConjugate

namespace ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.RawHodgeComparison
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] {J : AdjointFrames j L}
  [FiniteDimensional ℂ L] {P : HiggsData J} {D : PrincipalJet J}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G] [T2Space G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {g : ComplexLieChart e} {K : Subgroup G}


open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

/-- Differential of the ordinary comparison on harmonic vectors, in
the order (0,1),(1,0) and using the raw Higgs coordinates. -/
def verticalRate (P : HiggsData J) (u : V P) : OneForm J :=
  let b : Bar J := ⟨u.val.1,(toCycle P u).property.1⟩
  let p : Hol J := ⟨u.val.2,(toCycle P u).property.2.1⟩
  (higgsFactor • (b - barStar P p),higgsFactor • (p + holStar P b))

def rateAt (P : HiggsData J) (a : OneForm J) (i : ι) (z : ℂ) :=
  ((reductionAtlas P).frame (a.1.val i z),(reductionAtlas P).frame (a.2.val i z))

theorem rateAt_formula (u : V P) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    rateAt P (verticalRate P u) i z = rawDerivative P u i z := by
  refine Eq.trans ?_ (dH_formula (R := reductionAtlas P) (Φ := P.H) u i z hz).symm
  have hf : factor = higgsFactor := by rw [factor,higgsFactor,one_div]
  rw [hf,reductionAtlas_adj,reductionAtlas_adj]
  rfl

theorem rateAt_smul (r : ℂ) (a : OneForm J) (i : ι) (z : ℂ) :
    rateAt P (r • a) i z = r • rateAt P a i z := by
  change ((reductionAtlas P).frame (r • a.1.val i z),(reductionAtlas P).frame (r • a.2.val i z)) = _
  rw [map_smul,map_smul]; rfl

theorem rateAt_ext (P : HiggsData J) (a b : OneForm J)
    (h : ∀ i z, z ∈ (j.e i).target → rateAt P a i z = rateAt P b i z) : a = b := by
  apply form_ext
  intro i z hz
  exact ⟨(reductionAtlas P).frame.injective (congrArg Prod.fst (h i z hz)),
    (reductionAtlas P).frame.injective (congrArg Prod.snd (h i z hz))⟩

def signedRate (P : HiggsData J) (u : V P) : OneForm J :=
  verticalRate (oppositeData P) (flipV P u)

/-- The two rotations in the quotient by the actual infinitesimal
flat gauge action on the given solution and its opposite. -/
theorem signed_rotation [T2Space X] [CompactSpace X] (c : HitchinConnection P D) (u : V P) :
    (exactForms P).mkQ (verticalRate P (A P u)) =
      (-I) • (exactForms P).mkQ (verticalRate P u) ∧
    (exactForms (oppositeData P)).mkQ (signedRate P (A P u)) =
      I • (exactForms (oppositeData P)).mkQ (signedRate P u) := by
  constructor
  · rw [← map_smul]
    apply congrArg
    apply rateAt_ext P
    intro i z hz
    rw [rateAt_smul,rateAt_formula _ i z hz,rateAt_formula _ i z hz]
    exact (signed_comparison c u u i z hz).2.2.1
  · rw [← map_smul]
    apply congrArg
    apply rateAt_ext (oppositeData P)
    intro i z hz
    rw [rateAt_smul,signedRate,signedRate,rateAt_formula _ i z hz,rateAt_formula _ i z hz]
    exact (signed_comparison c u u i z hz).2.2.2.2

end ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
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
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

namespace Connection
open HiggsJets
namespace Product

variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}
  {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
  {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {c : HitchinConnection P D}


theorem verticalRate_flat (u : V P) : FlatAtFirstOrder P (verticalRate P u) := by
  have hs := (semiharmonic_at_zero P _ _).mpr (harmonic_pair u)
  have h : verticalRate P u = velocity (RotateSemiharmonicLift.representative hs) := by
    apply form_ext
    intro i z _
    rw [velBar,velHol,curvePart_representative]
    have hM : beltramiHiggs P (zeroBase j) i z = 0 :=
      zero_smul ℂ _
    rw [hM,add_zero,map_zero,sub_zero,add_comm (P.dag i z _)]
    exact ⟨rfl,rfl⟩
  rw [h]
  exact velocityFlat _

theorem signedRate_flat (u : V P) :
    FlatAtFirstOrder (oppositeData P) (signedRate P u) :=
  verticalRate_flat (flipV P u)

/-- A local holomorphic coordinate reads a tangent vector of the
flat quotient. Only first order flat directions are tested. -/
def TestsFlat (P : HiggsData Q.adjoint) (J : W →L[ℝ] W)
    (d : FlatQuotient P → W) : Prop :=
  ∀ b, FlatAtFirstOrder P b →
    d (I • (exactForms P).mkQ b) = J (d ((exactForms P).mkQ b))

/-- In any flat chart, checking the derivatives of the signed
comparison on harmonic inputs gives the positive rotation. -/
theorem rotation_from_flat (k : ProductCoordinates c M W)
    (a : W → W →L[ℝ] W) (d : FlatQuotient (oppositeData P) → W)
    (hd : TestsFlat (oppositeData P) (a 0) d)
    (he : ∀ u : V P, d ((exactForms (oppositeData P)).mkQ (signedRate P u)) = k.coord u)
    (u : V P) : a 0 (k.coord u) = k.coord (A P u) := by
  rw [← he,← hd _ (signedRate_flat u),← (signed_rotation c u).2,he]

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
