import ComplexFiberBundle.Geometry.HodgeVariation.JointTangentCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange

/-!
Li–Sheng, Proposition 6.25. The Dolbeault difference for the marked
isomonodromic splitting equals the conjugate Higgs field. First prove
the operator equation on the semiharmonic quotient itself. Then give
the equivalent formula in the tangent coordinates of the holomorphic
fibration and its hypercomplex fibers.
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


/-- The projection of the vertical harmonic representative is the
given vector in the joint quotient. No harmonic representative
existence theorem is assumed for an arbitrary Higgs class. -/
theorem vertical_represented (C : HitchinConnection P D₀)
    (u : SemiharmonicTangent C) (hu : tangentProjection C u = 0) :
    ∃ a : Pair P, sliceCoordinates C u = fiberMap P (dolClass P (ofPair a)) := by
  have hp : forgetCurve C u = classOf (zeroBase j) := by
    apply (baseEquiv j).injective
    rw [← tangentProjection_comparison C u,hu]
    change 0 = (baseChanges j).mkQ (0 : baseForms j)
    exact (map_zero _).symm
  obtain ⟨b,p,h,e⟩ := prescribedBeltrami C u (zeroBase j) hp
  have hc := (semiharmonic_at_zero P b p).mp h
  let a : Pair P := ⟨(b.val,p.val),verticalHarmonic_of_harmonicPair P b p hc⟩
  let r : cycles P.H := ⟨(b.val,p.val),hc.1⟩
  refine ⟨a,?_⟩
  rw [dolClass_of_pair P a r rfl,← e,sliceCoordinates_class]
  rfl

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- Both base representatives can be prescribed, even when the lifts
initially have unrelated representatives in the two quotient classes. -/
theorem rotation_on_classes (v : BaseTangent j)
    (u w : SemiharmonicTangent C)
    (pu : tangentProjection C u = v) (pw : tangentProjection C w = I • v)
    (ν₁ ν₂ : TeichTangent R.surface)
    (hu : IsomonodromicLift B ν₁ u) (hw : IsomonodromicLift B ν₂ w) :
    RotationIdentity C ((baseEquiv j).symm v) ((2:ℝ)⁻¹ • (u + I • w)) := by
  obtain ⟨μ,rfl⟩ := represented_base v
  rw [Equiv.symm_apply_apply]
  apply represented_rotation B μ u w ν₁ ν₂ hu hw
  · apply prescribedBeltrami
    apply (baseEquiv j).injective
    rw [← tangentProjection_comparison]
    exact pu
  · apply prescribedBeltrami
    apply (baseEquiv j).injective
    rw [← tangentProjection_comparison,base_i]
    exact pw

/-- First evaluate the operator difference at one conjugate base
vector. The chosen real lift is obtained by restricting the given
marked connection to real vectors. -/
theorem marked_value (s : RightInverse (projection (tangentProjection C)))
    (hs : MarkedSplitting B R s) (v : BaseTangent j) :
    ∃ h : HasHarmonicTheta P ((baseEquiv j).symm v),
      recordClass C (((dbarPart s).val -
        (canonicalDolbeault (tangentProjection C)).val) (toConj v)) =
        (fiberMap P (conjugateTheta P ((baseEquiv j).symm v) h),0) := by
  obtain ⟨u,ν₁,e₁,h₁⟩ := hs v
  obtain ⟨w,ν₂,e₂,h₂⟩ := hs (I • v)
  obtain ⟨h,eq⟩ := (rotation_on_classes B v u w (real_projection s e₁)
    (real_projection s e₂) ν₁ ν₂ h₁ h₂).1
  rw [splitting_value s e₁ e₂]
  exact ⟨h,Prod.ext eq rfl⟩

/-- Proposition 6.25 on the original joint tangent. The equality
is of operators on the whole conjugate tangent of the curve. The
faithful map recordClass retains both quotient coordinates. -/
theorem jointModuliDolbeaultDifference
    (s : RightInverse (projection (tangentProjection C)))
    (hs : MarkedSplitting B R s) :
    ∃ h : ∀ ξ : RealTangent j, HasHarmonicTheta P ξ,
      (fun z => recordClass C (((dbarPart s).val -
        (canonicalDolbeault (tangentProjection C)).val) z)) = twistValue P h := by
  have h (ξ : RealTangent j) : HasHarmonicTheta P ξ := by
    have h' := (marked_value B s hs (baseEquiv j ξ)).choose
    rwa [Equiv.symm_apply_apply] at h'
  refine ⟨h,?_⟩
  funext z
  exact (marked_value B s hs (ofConj z)).choose_spec

section Manifold
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.Lemma623 (part10)

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
  {M S : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [mM : IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace S] [ChartedSpace F S] [mS : IsManifold 𝓘(ℂ,F) ∞ S]
  {f : M → S} {s : S}
  {W H : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {K' : ModelWithCorners ℝ W H}
  [ChartedSpace H {y : M // f y = s}]
  [IsManifold K' ∞ {y : M // f y = s}]
  (A₁ A₂ A₃ : Lemma61.ComplexStructure K' {y : M // f y = s})
  (x : {y : M // f y = s})
  (e : TangentSpace K' x ≃ₗ[ℝ] vertical (modelProjection (E := E) (B := F) f x.val))
  (T : E ≃ₗ[ℂ] SemiharmonicTangent C)

variable (T₀ : F ≃ₗ[ℂ] BaseTangent j)

include mM mS in
/-- Formula in manifold tangent coordinates. The derivative of the
projection is the forgetful map and real lifts have constant marked
character to first order. On the fiber B is restriction of the total
complex structure and A is multiplication by i in Betti coordinates.
The real vertical value of Θ is recovered uniquely from its gauge
class, before comparison with the Dolbeault difference. -/
theorem jointModuliDolbeaultDifference_manifold
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) f)
    (L₀ : RealConnection (E := E) (B := F) f)
    (hC : ∀ (y : {y : M // f y = s}) (w : TangentSpace K' y),
      A₃.J y w = A₁.J y (A₂.J y w))
    (hB : ∀ u : TangentSpace K' x, (e (A₂.J x u)).val = I • (e u).val)
    (hA : BettiCoordinates A₁ x e T)
    (hp : ∀ y : E, tangentProjection C (T y) =
      T₀ (modelProjection (E := E) (B := F) f x.val y))
    (hl : ∀ v : F, ∃ ν : TeichTangent R.surface,
      IsomonodromicLift B ν (T ((L₀.lift x.val).val v))) :
    let p₀ := modelProjection (E := E) (B := F) f x.val
    let value := fun (v : F) (t : vertical p₀) =>
      thetaVector (F := F) x T ((baseEquiv j).symm (T₀ v)) t
    (∃! θ : F → vertical p₀, ∀ v, value v (θ v)) ∧
    ∀ θ : F → vertical p₀, (∀ v, value v (θ v)) →
      (fun z : Conj F => ((L₀.dbar x.val).val - (canonicalDolbeault p₀).val) z) =
        fun z => twistedCoefficient A₁ A₂ A₃ x e hC (θ (ofConj z)) := by
  intro p₀ value
  have harm (u : TangentSpace K' x) : ∃ a : Pair P,
      tensorCoordinates x e T u = fiberMap P (dolClass P (ofPair a)) := by
    apply vertical_represented C (T (e u).val)
    rw [hp]
    have h0 : p₀ (e u).val = 0 := (e u).property
    exact (congrArg T₀ h0).trans (map_zero _)
  have hproj (v : F) :
      tangentProjection C (T ((L₀.lift x.val).val v)) = T₀ v := by
    rw [hp]
    exact congrArg T₀ ((L₀.lift x.val).property v)
  have atVector (v : F) :
      (∃! t, value v t) ∧ ∀ t, value v t →
        ((L₀.dbar x.val).val - (canonicalDolbeault p₀).val) (toConj v) =
          twistedCoefficient A₁ A₂ A₃ x e hC t := by
    obtain ⟨ν₁,h₁⟩ := hl v
    obtain ⟨ν₂,h₂⟩ := hl (I • v)
    have he := (hproj (I • v)).trans (T₀.map_smul I v)
    exact chart_comparison A₁ A₂ A₃ x e T hf L₀ hC hB hA harm v _
      (rotation_on_classes B (T₀ v) _ _ (hproj v) he ν₁ ν₂ h₁ h₂)
  constructor
  · refine ⟨fun v => (atVector v).1.choose,fun v => (atVector v).1.choose_spec.1,?_⟩
    intro θ hθ
    exact funext (fun v => (atVector v).1.choose_spec.2 (θ v) (hθ v))
  · intro θ hθ
    funext z
    exact (atVector (ofConj z)).2 _ (hθ _)

end Manifold

end ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
end
