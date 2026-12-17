import ComplexFiberBundle.Geometry.Energy.JointVertical

/-! Compare the coordinate vertical tangent with the harmonic space in
a marked product. The vertical restriction of the energy potential is
the stated paper input. It ensures that the canonical vertical map
loses no harmonic direction. -/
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

/-- Tangent coordinates of the product of Teichmüller space and the
marked character variety, at the fixed Hitchin representative. -/
structure ProductCoordinates (c : HitchinConnection P D) (M W : Type*)
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  base : M ≃ₗ[ℝ] BaseTangent j
  joint : (M × W) ≃ₗ[ℝ] SemiharmonicTangent c
  forget : ∀ y : M × W, tangentProjection c (joint y) = base y.1

namespace ProductCoordinates
variable (k : ProductCoordinates c M W)

/-- A harmonic vertical vector expressed in the marked coordinates. -/
def coord : V P →ₗ[ℝ] W where
  toFun v := (k.joint.symm (verticalMap c v).val).2
  map_add' u v := by rw [map_add,Submodule.coe_add,map_add]; rfl
  map_smul' r v := by
    have e : verticalMap c (r • v) = r • verticalMap c v :=
      map_smul ((verticalMap c).restrictScalars ℝ) r v
    rw [e,Submodule.coe_smul_of_tower,map_smul]
    rfl

theorem coord_spec (v : V P) :
    k.joint (0,k.coord v) = (verticalMap c v).val := by
  have hf := k.forget (k.joint.symm (verticalMap c v).val)
  rw [k.joint.apply_symm_apply,show tangentProjection c (verticalMap c v).val = 0 from
    (verticalMap c v).property] at hf
  have he := k.base.injective (hf.symm.trans (map_zero k.base).symm)
  apply k.joint.symm.injective
  rw [k.joint.symm_apply_apply]
  exact Prod.ext he.symm rfl

theorem coord_onto : Function.Surjective k.coord := by
  intro u
  have hz : tangentProjection c (k.joint (0,u)) = 0 :=
    (k.forget (0,u)).trans (map_zero k.base)
  obtain ⟨v,hv⟩ := verticalMap_onto c ⟨_,hz⟩
  refine ⟨v,?_⟩
  have h : k.joint (0,k.coord v) = k.joint (0,u) :=
    (k.coord_spec v).trans (congrArg Subtype.val hv)
  exact congrArg Prod.snd (k.joint.injective h)

/-- Line 2784, restricted to two vertical directions. -/
def Potential (E : M × W → ℝ) (i : M →L[ℝ] M) (a : W → W →L[ℝ] W) : Prop :=
  ∀ v w : V P, energyLeviTwoForm E i a (0,0) (0,k.coord v) (0,k.coord w) =
    omegaA P v w

theorem coord_injective (hp : k.Potential E i a) : Function.Injective k.coord := by
  intro v w he
  by_contra hn
  have hz : k.coord (v-w) = 0 := by rw [map_sub,he,sub_self]
  have h := hp (v-w) (A P (v-w))
  rw [hz,show ((0:M),(0:W)) = 0 from rfl,map_zero,zero_apply,
    omegaA,g_A P c] at h
  exact (g_pos P c (sub_ne_zero.mpr hn)).ne h

theorem vertical_injective (hp : k.Potential E i a) : Function.Injective (verticalMap c) := by
  intro v w he
  apply k.coord_injective hp
  exact congrArg (fun u : LinearMap.ker (tangentProjection c) => (k.joint.symm u.val).2) he

def harmonic (hp : k.Potential E i a) : W ≃ₗ[ℝ] V P :=
  (LinearEquiv.ofBijective k.coord ⟨k.coord_injective hp,k.coord_onto⟩).symm

def inclusion (hp : k.Potential E i a) : V P ≃ₗ[ℂ] LinearMap.ker (tangentProjection c) :=
  LinearEquiv.ofBijective (verticalMap c) ⟨k.vertical_injective hp,verticalMap_onto c⟩

theorem coord_harmonic (hp : k.Potential E i a) (u : W) :
    k.coord (k.harmonic hp u) = u := (k.harmonic hp).symm_apply_apply u

theorem harmonic_coord (hp : k.Potential E i a) (v : V P) :
    k.harmonic hp (k.coord v) = v := (k.harmonic hp).apply_symm_apply v

theorem harmonic_class (hp : k.Potential E i a) (u : W) :
    sliceCoordinates c (k.joint (0,u)) = fiberMap P (toClass P (k.harmonic hp u)) := by
  have he := k.coord_spec (k.harmonic hp u)
  rw [k.coord_harmonic] at he
  rw [he,verticalMap_class]

/-- Horizontal lift in the product, with fixed character component. -/
def lift : BaseTangent j →ₗ[ℝ] SemiharmonicTangent c :=
  k.joint.toLinearMap.comp ((LinearMap.inl ℝ M W).comp k.base.symm.toLinearMap)

theorem lift_proj (b : BaseTangent j) : tangentProjection c (k.lift b) = b := by
  change tangentProjection c (k.joint (k.base.symm b,0)) = b
  rw [k.forget]
  exact k.base.apply_symm_apply b

variable {U : Transport X G} (B₀ : Frames Z N U (ofHitchin c))
  (R : ReducedSurface Z N U K)

def Marked : Prop :=
  ∀ m : M, ∃ ν : TeichTangent R.surface, IsomonodromicLift B₀ ν (k.joint (m,0))

theorem has_theta (hm : k.Marked B₀ R) : ∀ ξ, HasHarmonicTheta P ξ := by
  intro ξ
  let b := baseEquiv j ξ
  obtain ⟨ν,hν⟩ := hm (k.base.symm b)
  obtain ⟨η,hη⟩ := hm (k.base.symm (I • b))
  have h := (rotation_on_classes B₀ b (k.lift b) (k.lift (I • b))
    (k.lift_proj b) (k.lift_proj _) ν η hν hη).1.choose
  rwa [show b = baseEquiv j ξ from rfl,Equiv.symm_apply_apply] at h

end ProductCoordinates

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
