import ComplexFiberBundle.Geometry.HodgeVariation.PairedLiftExactCorrection

/-!
The rotated vertical average gives a harmonic representative of iΘ.
Rotate the i-multiple of the original harmonic average to recover a
representative of Θ itself. This avoids any assumption that an arbitrary
Dolbeault class already has a harmonic representative.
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


abbrev Pair (P : HiggsData J) :=
  FiberRotationOnHarmonicClasses.HarmonicPair (reductionAtlas P) P.H

abbrev HarmonicClass (P : HiggsData J) :=
  HarmonicDomain (reductionAtlas P) P.H

def dolClass (P : HiggsData J) (v : HarmonicClass P) : VerticalDeformation P :=
  (verticalEquiv P).symm v.val

theorem dolClass_of_pair (P : HiggsData J) (v : Pair P) (r : cycles P.H)
    (hr : r.val = v.val) :
    dolClass P (ofPair v) = (gauges P.H).mkQ r := by
  unfold dolClass
  exact (verticalEquiv P).symm_apply_eq.mpr (verticalEquiv_mkQ P r v hr).symm

/-- Harmonic classes over the actual Dolbeault class of Θ.
The witness is constructed below from the marked lifts. -/
def HasHarmonicTheta (P : HiggsData J) (ξ : RealTangent j) : Prop :=
  ∃ a : Pair P, project a = verticalEquiv P (thetaAt P ξ)

def harmonicTheta (P : HiggsData J) (ξ : RealTangent j)
    (h : HasHarmonicTheta P ξ) : HarmonicClass P :=
  ⟨verticalEquiv P (thetaAt P ξ),h⟩

theorem harmonicTheta_class (P : HiggsData J) (ξ : RealTangent j)
    (h : HasHarmonicTheta P ξ) :
    dolClass P (harmonicTheta P ξ h) = thetaAt P ξ :=
  (verticalEquiv P).symm_apply_apply _

/-- In Dolbeault coordinates, multiplication by i on the (1,0)-part
of the conjugate twist amounts to i J_A applied to the real vector.
J_A is defined using the derivative of the Betti comparison. -/
def conjugateTheta (P : HiggsData J) (ξ : RealTangent j)
    (h : HasHarmonicTheta P ξ) : VerticalDeformation P :=
  I • dolClass P (JA (harmonicTheta P ξ h))

private theorem timesI_harmonic (P : HiggsData J) (b : Bar J) (p : Hol J)
    (h : JointDolbeault.HarmonicPair P b p) :
    JointDolbeault.HarmonicPair P (I • b) (I • p) := by
  refine ⟨(cycles P.H).smul_mem I h.1,?_⟩
  intro i z hz
  change ChernAt P i (fun w => I • b.val i w) z ⁅_, I • p.val i z⁆
  rw [lie_smul]
  exact ChernAt.scale (h.2 i z hz) I

private theorem rotate_timesI (P : HiggsData J) (a b : Pair P) (e : b.val = I • a.val) :
    (rotate b).val = (-I) • (rotate a).val := by
  have h₁ (i : ι) (z : ℂ) : b.val.1 i z = I • a.val.1 i z :=
    congrArg (fun y => y.1 i z) e
  have h₂ (i : ι) (z : ℂ) : b.val.2 i z = I • a.val.2 i z :=
    congrArg (fun y => y.2 i z) e
  apply Prod.ext
  · funext i z
    change I • (reductionAtlas P).adj i z (b.val.2 i z) =
      (-I) • (I • (reductionAtlas P).adj i z (a.val.2 i z))
    rw [h₂,reductionAtlas_adj,reductionAtlas_adj,map_smulₛₗ,Complex.conj_I,smul_comm]
  · funext i z
    change (-I) • (reductionAtlas P).adj i z (b.val.1 i z) =
      (-I) • ((-I) • (reductionAtlas P).adj i z (a.val.1 i z))
    rw [h₁,reductionAtlas_adj,reductionAtlas_adj,map_smulₛₗ,Complex.conj_I]

/-- An explicit harmonic representative of Θ and the ensuing conjugate
twist from the two genuine vertical coefficients. -/
theorem undo_rotation [T2Space X] [CompactSpace X]
    (P : HiggsData J) (ξ : RealTangent j) (b : Bar J) (p : Hol J)
    (hp : JointDolbeault.HarmonicPair P b p)
    (a : Pair P) (ha : a.val = (b.val,p.val))
    (r : cycles P.H) (hr : r.val = (rotate a).val)
    (hq : (gauges P.H).mkQ r = verticalB P (thetaAt P ξ)) :
    ∃ h : HasHarmonicTheta P ξ, conjugateTheta P ξ h = dolClass P (ofPair a) := by
  let y : cycles P.H := ⟨(b.val,p.val),hp.1⟩
  let a' : Pair P := ⟨((I • b).val,(I • p).val),
    verticalHarmonic_of_harmonicPair P _ _ (timesI_harmonic P b p hp)⟩
  have he : a'.val = I • a.val := by rw [ha]; rfl
  have hd : ((-I) • r : cycles P.H).val = (rotate a').val := by
    rw [rotate_timesI P a a' he,← hr]
    rfl
  have hclass : dolClass P (ofPair (rotate a')) = thetaAt P ξ := by
    rw [dolClass_of_pair P _ _ hd,map_smul,hq]
    change (-I) • (I • thetaAt P ξ) = _
    rw [smul_smul,neg_mul,I_mul_I,neg_neg,one_smul]
  have hrep : project (rotate a') = verticalEquiv P (thetaAt P ξ) :=
    (verticalEquiv P).symm_apply_eq.mp hclass
  let h : HasHarmonicTheta P ξ := ⟨rotate a',hrep⟩
  refine ⟨h,?_⟩
  have hd' : (-(I • y) : cycles P.H).val = (rotate (rotate a')).val := by
    rw [rotate_twice, he,ha]
    rfl
  have hJ : JA (harmonicTheta P ξ h) = ofPair (rotate (rotate a')) :=
    Subtype.ext (class_of_rotation (reductionPairing P) _ (rotate a') hrep).symm
  rw [conjugateTheta,hJ,dolClass_of_pair P _ _ hd',dolClass_of_pair P a y ha.symm,
    map_neg,map_smul,smul_neg,smul_smul,I_mul_I,neg_one_smul,neg_neg]

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {D : Transport X G} {K : CompactForm V G}
  {C : HitchinConnection P D₀} (B : Frames V A D (ofHitchin C))
  {R : ReducedSurface V A D K}


/-- The average in the original joint tangent equals the image of the
conjugate Higgs field. This proof precedes any choice of manifold
coordinates, horizontal distribution on a chart, or chart metric. -/
theorem average_twist [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (μ : BeltramiRep j) (β₁ β₂ : Bar J) (ψ₁ ψ₂ : Hol J)
    (h₁ : Semiharmonic P μ β₁ ψ₁)
    (h₂ : Semiharmonic P (scaleBeltrami I μ) β₂ ψ₂)
    (ν₁ ν₂ : TeichTangent R.surface)
    (hx₁ : IsomonodromicLift B ν₁ (tangentClass C (representative h₁)))
    (hx₂ : IsomonodromicLift B ν₂ (tangentClass C (representative h₂))) :
    let U := (2:ℝ)⁻¹ • (tangentClass C (representative h₁) +
      I • tangentClass C (representative h₂))
    ∃ h : HasHarmonicTheta P (classOf μ),
      sliceCoordinates C U = fiberMap P (conjugateTheta P (classOf μ) h) := by
  obtain ⟨_,_,r,_,_,_,_,hr,_,hq,_⟩ :=
    pairedLiftExactCorrection B μ β₁ β₂ ψ₁ ψ₂ h₁ h₂ ν₁ ν₂ hx₁ hx₂
  obtain ⟨_,_,_,_,_,hp,a,ha,_,hi,_,_,_,_,hf⟩ :=
    rotatedVerticalLift P C μ β₁ β₂ ψ₁ ψ₂ h₁ h₂
  have he : r.val = (rotate a).val := by
    rw [hr,hf]
    simp only [rotationCoefficients,Complex.ofReal_inv,Complex.ofReal_ofNat]
  obtain ⟨h,hc⟩ := undo_rotation P (classOf μ) _ _ hp a ha r he hq
  have ht : tangentClass C (totalComplex P (representative h₂)) =
      I • tangentClass C (representative h₂) := (tangentClass C).map_smul I _
  rw [ht] at hi
  refine ⟨h,?_⟩
  rw [hc]
  exact (tangentCoordinates C).symm.injective hi.symm

end ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
end
