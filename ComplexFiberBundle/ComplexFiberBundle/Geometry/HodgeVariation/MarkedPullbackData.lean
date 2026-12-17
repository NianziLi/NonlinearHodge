import ComplexFiberBundle.Geometry.HodgeVariation.JointLeviForm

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
    {F : HiggsMorphisms.Object S} {x : F.total.carrier}
    {φ : ComplexManifold.HolomorphicMap S T}
    {f : ComplexManifold.HolomorphicMap F.total J.total}

namespace JointTangent

variable (d : JointTangent J (f x) c) (k : ProductCoordinates c M W)
    (hp : k.Potential E i a) (H : ∀ ξ, HasHarmonicTheta P ξ)
    (z : VerticalChange F x J (f x))

/-- The local data have the geometric meaning of a marked comparison.
The GM lift keeps the marked character fixed and the other lift is
orthogonal for the pulled back Levi form. On the fiber use the harmonic
adjoint swap and the integral Hitchin metric. -/
structure MarkedData (d : JointTangent J (f x) c) (k : ProductCoordinates c M W)
    (hp : k.Potential E i a) (z : VerticalChange F x J (f x))
    (s : NativeReconstruction F x) : Prop where
  flat : ∀ μ : S.model, (d.toProduct k (z.total (s.gm.val μ))).2 = 0
  orthogonal : ∀ (μ : S.model) v, d.levi k E i a (z.total (s.symplectic.val μ)) (z.vert v) = 0
  adjoint : ∀ v, d.toHarmonic k hp (z.vert (s.A v)) = A P (d.toHarmonic k hp (z.vert v))
  dolbeault : ∀ v, s.B v = I • v
  metric : ∀ v w, s.metric v w = g P (d.toHarmonic k hp (z.vert v))
    (d.toHarmonic k hp (z.vert w))

/-- The vanishing of the character component suffices to recognize the
actual pullback of the isomonodromic lift. -/
theorem stationary_iff (s : NativeLift F x) (μ : S.model) :
    (d.toProduct k (z.total (s.val μ))).2 = 0 ↔
      z.total (s.val μ) = (d.native k hp H).gm.val (z.base μ) := by
  let u := d.total (z.total (s.val μ))
  have he : tangentProjection c u = d.base (z.base μ) := by
    unfold u
    erw [d.project_total,z.over,s.property]
  have h := k.forget (k.joint.symm u)
  rw [k.joint.apply_symm_apply,he] at h
  have hb : (k.joint.symm u).1 = k.base.symm (d.base (z.base μ)) :=
    k.base.eq_symm_apply.mpr h.symm
  constructor
  · intro h₂
    apply d.total.injective
    erw [d.gm_total]
    exact k.joint.symm.injective ((Prod.ext hb h₂).trans
      (k.joint.symm_apply_apply (k.base.symm (d.base (z.base μ)),0)).symm)
  · intro h₂
    change (k.joint.symm (d.total (z.total (s.val μ)))).2 = 0
    erw [h₂,d.gm_total]
    exact congrArg Prod.snd (k.joint.symm_apply_apply _)

theorem data_iff (hs : k.Symplectic E i a (k.corrected H))
    (s : NativeReconstruction F x) :
    d.MarkedData k hp z s ↔ z.Matches (d.native k hp H) s := by
  let r := d.native k hp H
  have he := z.energy_orthogonal_iff (d.levi k E i a) (d.nondegenerate k hp)
    r.symplectic (d.horizontal k hp H hs) s.symplectic s.symplectic
  constructor
  · intro h
    refine ⟨fun μ => (d.stationary_iff k hp H z s.gm μ).mp (h.flat μ),?_,?_,?_,h.metric⟩
    · have eq := he.mp h.orthogonal
      intro μ
      erw [eq,z.lift_eq]
    · intro v
      apply (d.toHarmonic k hp).injective
      rw [h.adjoint,d.native_A]
    · intro v
      rw [h.dolbeault,map_smul,d.dolbeault]
  · intro h
    refine ⟨fun μ => (d.stationary_iff k hp H z s.gm μ).mpr (h.gm μ),?_,?_,?_,h.metric⟩
    · exact he.mpr (z.lift_unique _ _ _ h.symplectic)
    · intro v
      rw [h.A,d.native_A]
    · intro v
      apply z.vert.injective
      rw [h.B,d.dolbeault,map_smul]

end JointTangent

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
