import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDolbeaultCalculation

/-!
Pass from the deformation quotient to manifold tangent coordinates.
The Betti complex structure is specified by its action on connection
derivatives. Neither the horizontal lift nor Θ occurs in this definition.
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

/-- The same real tangent vector written in the joint deformation quotient. -/
def tensorCoordinates (u : TangentSpace K' x) : JointTangent P :=
  sliceCoordinates C (T (e u).val)

/-- Multiplication by i in the comparison with connection coefficients,
the definition of the Betti complex structure. The tested curves are the
affine variations of the actual Chern and Higgs coefficients. -/
def BettiCoordinates : Prop :=
  ∀ (u : TangentSpace K' x) (a b : Pair P),
    tensorCoordinates x e T u = fiberMap P (dolClass P (ofPair a)) →
    tensorCoordinates x e T (A₁.J x u) = fiberMap P (dolClass P (ofPair b)) →
    ∀ i z, z ∈ (j.e i).target →
      comparisonDerivative b i z = I • comparisonDerivative a i z

omit mM mS in
/-- A vector with harmonic representative a is sent to the class
JA(a). Multiplication by i is tested before the gauge quotient. -/
theorem betti_action [T2Space X] [CompactSpace X]
    (hA : BettiCoordinates A₁ x e T)
    (hreps : ∀ u : TangentSpace K' x, ∃ a : Pair P,
      tensorCoordinates x e T u = fiberMap P (dolClass P (ofPair a)))
    (u : TangentSpace K' x) (a : HarmonicClass P)
    (h : tensorCoordinates x e T u = fiberMap P (dolClass P a)) :
    tensorCoordinates x e T (A₁.J x u) = fiberMap P (dolClass P (JA a)) := by
  obtain ⟨α,hα⟩ := a.property
  obtain ⟨b,hb⟩ := hreps (A₁.J x u)
  have ea : ofPair α = a := Subtype.ext hα
  have h' := hA u α b (ea.symm ▸ h) hb
  have eb : b = rotate α := by
    apply comparison_injective
    intro i z hz
    rw [h' i z hz,comparison_rotate α i z hz]
  have ej : ofPair b = JA a := by
    rw [eb]
    exact Subtype.ext (class_of_rotation (reductionPairing P) a α hα)
  rw [← ej]
  exact hb

/-- The vertical coefficient of i A_C applied to the conjugate of
the holomorphic component of t, with B as the fiber complex structure. -/
def twistedCoefficient
    (hC : ∀ (y : {y : M // f y = s}) (w : TangentSpace K' y),
      A₃.J y w = A₁.J y (A₂.J y w))
    (t : vertical (modelProjection (E := E) (B := F) f x.val)) : QuotientModel E F :=
  (I • (e (realCoordinate A₂ x
    ⟨Lemma61.complexify (A₁.J x) (Lemma61.bar (part10 A₂ x (e.symm t)).val),
      barImage_mem A₁ A₂ A₃ hC x (e.symm t)⟩)).val,0)

/-- In a manifold chart, the vertical value of Θ is determined by its
Dolbeault cocycle, independently of the choice of a tangent frame. -/
def thetaVector (ξ : RealTangent j)
    (t : vertical (modelProjection (E := E) (B := F) f x.val)) : Prop :=
  sliceCoordinates C (T t.val) = fiberMap P (thetaAt P ξ)

omit mM mS in
theorem theta_unique (ξ : RealTangent j)
    {t v : vertical (modelProjection (E := E) (B := F) f x.val)}
    (ht : thetaVector (F := F) x T ξ t) (hv : thetaVector (F := F) x T ξ v) : t = v :=
  Subtype.ext (T.injective (sliceCoordinates_injective C (ht.trans hv.symm)))

include mM mS in
theorem chart_comparison [T2Space X] [CompactSpace X]
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,F) f)
    (L₀ : RealConnection (E := E) (B := F) f)
    (hC : ∀ (y : {y : M // f y = s}) (w : TangentSpace K' y),
      A₃.J y w = A₁.J y (A₂.J y w))
    (hB : ∀ u : TangentSpace K' x, (e (A₂.J x u)).val = I • (e u).val)
    (hA : BettiCoordinates A₁ x e T)
    (hreps : ∀ u : TangentSpace K' x, ∃ a : Pair P,
      tensorCoordinates x e T u = fiberMap P (dolClass P (ofPair a)))
    (v : F) (ξ : RealTangent j)
    (hr : RotationIdentity C ξ ((2:ℝ)⁻¹ •
      (T ((L₀.lift x.val).val v) + I • T ((L₀.lift x.val).val (I • v))))) :
    (∃! t, thetaVector (F := F) x T ξ t) ∧
    ∀ t, thetaVector (F := F) x T ξ t →
      ((L₀.dbar x.val).val - (canonicalDolbeault
        (modelProjection (E := E) (B := F) f x.val)).val) (toConj v) =
        twistedCoefficient A₁ A₂ A₃ x e hC t := by
  obtain ⟨hU,_,criterion⟩ := dolbeault_iff f hf L₀ s A₁ A₂ A₃ hC x e hB v
  let U := (2:ℝ)⁻¹ • ((L₀.lift x.val).val v + I • (L₀.lift x.val).val (I • v))
  let u := e.symm ⟨U,hU⟩
  obtain ⟨a,ha,hJA⟩ := hr.2
  have hu : tensorCoordinates x e T u = fiberMap P (dolClass P a) := by
    unfold tensorCoordinates u U
    rw [e.apply_symm_apply]
    dsimp only
    rw [← IsScalarTower.algebraMap_smul ℂ ((2:ℝ)⁻¹), map_smul T, map_add T, map_smul T]
    exact ha
  have hh := betti_action A₁ x e T hA hreps u a hu
  rw [hJA] at hh
  change sliceCoordinates C (T (e (A₁.J x u)).val) = fiberMap P (I • thetaAt P ξ) at hh
  rw [map_smul] at hh
  let t := e (-(A₂.J x (A₁.J x u)))
  have ht : thetaVector (F := F) x T ξ t := by
    unfold thetaVector t
    rw [map_neg]
    change sliceCoordinates C (T (-(e (A₂.J x (A₁.J x u))).val)) = _
    rw [hB,map_neg,map_smul,map_neg,map_smul,hh,smul_smul,I_mul_I,neg_one_smul,neg_neg]
  refine ⟨⟨t,ht,fun b hb => theta_unique x T ξ hb ht⟩,?_⟩
  intro b hb
  rw [theta_unique x T ξ hb ht]
  apply (criterion t).mp
  change A₁.J x u = A₂.J x (e.symm (e (-(A₂.J x (A₁.J x u)))))
  rw [e.symm_apply_apply,map_neg,A₂.square,neg_neg]

end ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
end
