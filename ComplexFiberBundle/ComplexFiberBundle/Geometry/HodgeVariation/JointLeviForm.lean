import ComplexFiberBundle.Geometry.HodgeVariation.JointTwistedLaws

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

variable {S : ComplexManifold} {J : HiggsMorphisms.Object S}
  {x : J.total.carrier}

namespace JointTangent
variable (d : JointTangent J x c) (k : ProductCoordinates c M W)
  (hp : k.Potential E i a) (H : ∀ ξ, HasHarmonicTheta P ξ)

/-- Differential of the change from native tangent to marked product
coordinates. -/
def toProduct : J.total.model ≃ₗ[ℝ] M × W :=
  (d.total.restrictScalars ℝ).trans k.joint.symm

theorem vertical_product (v : NativeVertical J x) :
    d.toProduct k v.val = (0,k.coord (d.toHarmonic k hp v)) := by
  apply k.joint.injective
  change k.joint (k.joint.symm (d.total v.val)) = _
  erw [k.joint.apply_symm_apply,k.coord_spec,d.total_vertical k hp]

/-- The Levi form paired with vertical vectors, transported via the
actual differential between marked and native coordinates. -/
def levi (E : M × W → ℝ) (i : M →L[ℝ] M) (a : W → W →L[ℝ] W) :
    J.total.model →ₗ[ℝ] (NativeVertical J x →ₗ[ℝ] ℝ) :=
  let p := d.toProduct k
  let f : NativeVertical J x →ₗ[ℝ] M × W :=
    p.toLinearMap.comp ((NativeVertical J x).subtype.restrictScalars ℝ)
  let L := energyLeviTwoForm E i a (0,0)
  { toFun := fun v => (L (p v)).toLinearMap.comp f
    map_add' := by
      intro v w
      apply LinearMap.ext
      intro u
      change L (p (v+w)) (f u) = L (p v) (f u) + L (p w) (f u)
      rw [map_add,map_add,add_apply]
    map_smul' := by
      intro t v
      apply LinearMap.ext
      intro u
      change L (p (t • v)) (f u) = t • L (p v) (f u)
      rw [map_smul,map_smul,smul_apply] }

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [FiniteDimensional ℝ W] in
theorem levi_apply (v : J.total.model) (w : NativeVertical J x) :
    d.levi k E i a v w = energyLeviTwoForm E i a (0,0)
      (d.toProduct k v) (d.toProduct k w.val) := rfl

include hp in
theorem nondegenerate (v : NativeVertical J x)
    (hv : ∀ w, d.levi k E i a v.val w = 0) : v = 0 := by
  by_contra hn
  let f := d.toHarmonic k hp
  have h := hv (f.symm (A P (f v)))
  erw [d.levi_apply,d.vertical_product k hp,d.vertical_product k hp,
      f.apply_symm_apply,hp _ _,omegaA,g_A P c] at h
  exact (g_pos P c ((map_ne_zero_iff _ f.injective).mpr hn)).ne h.symm

theorem horizontal (hs : k.Symplectic E i a (k.corrected H))
    (μ : S.model) (v : NativeVertical J x) :
    d.levi k E i a ((d.native k hp H).symplectic.val μ) v = 0 := by
  erw [d.levi_apply,d.vertical_product k hp]
  change energyLeviTwoForm E i a (0,0)
    (k.joint.symm (d.total ((d.native k hp H).symplectic.val μ))) _ = 0
  erw [d.symplectic_total]
  exact (hs _).2 _

end JointTangent

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
