import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSemisimpleReconstruction
import ComplexFiberBundle.Geometry.HodgeVariation.HitchinReesFlat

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
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

namespace Connection
open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open Horizontal
variable [T2Space X] [CompactSpace X]
  {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
  {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}

open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
open Mixed
open ComplexFiberBundle.Geometry.HodgeVariation.JointComparison
variable {P : HiggsData Q.adjoint} {D : PrincipalJet Q.adjoint}
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open NzLean.VariationNonabelianHodgeStructure.LiftComparison
open NonlinearHodge.PaperGeometry.ComplexConnections
open NonlinearHodge.PaperGeometry.SemisimpleEnergy
open GaugeEnergy

variable {p : X} {κ : Type*} {N : ParallelCover X p κ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℝ Z]
  [ChartedSpace Z G] [LieGroup 𝓘(ℂ, Z) ∞ G]
  {K : CompactForm Z G} [ConnectedSpace X]
variable {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {E : M × W → ℝ} {s₀ : M} {μ : BaseTangent j → M}
  {i : M →L[ℝ] M} {a : W → W →L[ℝ] W}
  {c : HitchinConnection P D}

namespace Product


open NonlinearHodge.PaperGeometry

universe u
variable {S T : ComplexManifold.{u}} {J : HiggsMorphisms.Object T}
    {Drel : HiggsMorphisms.Object S} {x : Drel.total.carrier}
    {φ : ComplexManifold.HolomorphicMap S T}
    {f : ComplexManifold.HolomorphicMap Drel.total J.total}

namespace JointTangent

open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

variable (d : JointTangent J (f x) c) (k : ProductCoordinates c M W)
  (hp : k.Potential E i a) (H : ∀ ξ, HasHarmonicTheta P ξ)
  (z : VerticalChange Drel x J (f x))

/-- The vertical vector at a given base tangent is represented in
marked frames by the residual type derivatives of the fixed λ-family.
This condition mentions no contraction cycle. -/
def IsSectionResidue (d : JointTangent J (f x) c)
    (z : VerticalChange Drel x J (f x)) (μ : S.model) (v : NativeVertical Drel x) : Prop :=
  ∀ m : BeltramiRep j, baseEquiv j (classOf m) = d.base (z.base μ) →
    ∃ u : cycles P.H, IsLimit (hitchinData c m) u ∧
      sliceCoordinates c (d.total (z.total v.val)) = fiberMap P ((gauges P.H).mkQ u)

/-- A linear operator is constructed directly on the relative tangent. -/
def sectionField : S.model →ₗ[ℂ] NativeVertical Drel x :=
  z.vert.symm.toLinearMap.comp (((d.toHarmonic k hp).symm.toLinearMap).comp
    ((thetaOperator P H).comp (d.base.toLinearMap.comp z.base)))

theorem sectionField_value (μ : S.model) :
    d.toHarmonic k hp (z.vert (d.sectionField k hp H z μ)) =
      thetaOperator P H (d.base (z.base μ)) := by
  change d.toHarmonic k hp (z.vert (z.vert.symm ((d.toHarmonic k hp).symm _))) = _
  rw [z.vert.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rfl

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem residue_of_class (μ : S.model) (v : NativeVertical Drel x) :
    d.IsSectionResidue z μ v ↔
      sliceCoordinates c (d.total (z.total v.val)) =
        fiberMap P (thetaAt P ((baseEquiv j).symm (d.base (z.base μ)))) := by
  constructor
  · intro hr
    obtain ⟨m,hm⟩ := represented_base (d.base (z.base μ))
    obtain ⟨u,hu,hc⟩ := hr m hm
    rw [hc,residue_class P (hitchinData c m) hu
      ((baseEquiv j).eq_symm_apply.mpr hm)]
  · intro hc m hm
    refine ⟨thetaCycle P.H m,theta_limit (hitchinData c m),?_⟩
    rw [hc,← hm,Equiv.symm_apply_apply]
    rfl

theorem sectionField_residue (μ : S.model) :
    d.IsSectionResidue z μ (d.sectionField k hp H z μ) := by
  apply (d.residue_of_class z _ _).mpr
  erw [z.vertical,d.total_vertical k hp,verticalMap_class,d.sectionField_value,thetaOperator_eq]

theorem residue_unique (μ : S.model) (v : NativeVertical Drel x)
    (hv : d.IsSectionResidue z μ v) : v = d.sectionField k hp H z μ := by
  have h := (d.residue_of_class z μ _).mp hv
  have h' := (d.residue_of_class z μ _).mp (d.sectionField_residue k hp H z μ)
  apply z.vert.injective
  apply Subtype.ext
  erw [← z.vertical,← z.vertical]
  exact d.total.injective (sliceCoordinates_injective c (h.trans h'.symm))

include hp H in
/-- There is a unique complex linear relative field with the given
residual action. Neither a KS class formula nor a choice of frames for
the residue after taking the limit is assumed. -/
theorem unique_residual_field :
    ∃! θ : S.model →ₗ[ℂ] NativeVertical Drel x,
      ∀ μ, d.IsSectionResidue z μ (θ μ) :=
  ⟨d.sectionField k hp H z,d.sectionField_residue k hp H z,
    fun _ h => LinearMap.ext fun μ => d.residue_unique k hp H z μ _ (h μ)⟩

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem reads_of_residue
    (cover : VerticalChange.CoveredBy Drel J φ f)
    (inv : VerticalChange.FiberInverse cover x)
    (hr : ∀ μ, d.IsSectionResidue (VerticalChange.ofFiberInverse cover inv)
      μ (verticalHiggs Drel x μ)) : d.ReadsClass φ :=
  fun μ => (d.residue_of_class (VerticalChange.ofFiberInverse cover inv) μ _).mp (hr μ)

end JointTangent

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
