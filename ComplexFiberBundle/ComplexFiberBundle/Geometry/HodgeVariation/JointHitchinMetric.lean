import ComplexFiberBundle.Geometry.HodgeVariation.JointTangentFrame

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

def transport (u : V P →ₗ[ℝ] V P) :
    NativeVertical J x →ₗ[ℝ] NativeVertical J x :=
  ((d.toHarmonic k hp).symm.restrictScalars ℝ).toLinearMap.comp
    (u.comp ((d.toHarmonic k hp).restrictScalars ℝ).toLinearMap)

/-- Both lifts and the vertical metric on the original tangent.
The first lift comes from the marked product and the second
will be characterized by the energy Levi form. -/
def native : NativeReconstruction J x where
  gm := d.lift k.lift k.lift_proj
  symplectic := d.lift (k.corrected H) (k.corrected_proj H)
  A := d.transport k hp (A P)
  B := d.transport k hp (B P)
  metric v w := g P (d.toHarmonic k hp v) (d.toHarmonic k hp w)

theorem native_A (v) :
    d.toHarmonic k hp ((d.native k hp H).A v) = A P (d.toHarmonic k hp v) :=
  (d.toHarmonic k hp).apply_symm_apply _

theorem native_B (v) :
    d.toHarmonic k hp ((d.native k hp H).B v) = B P (d.toHarmonic k hp v) :=
  (d.toHarmonic k hp).apply_symm_apply _

theorem dolbeault (v) : (d.native k hp H).B v = I • v := by
  apply (d.toHarmonic k hp).injective
  rw [d.native_B,map_smul,B_apply]

theorem native_metric (v w) :
    (d.native k hp H).metric v w = g P (d.toHarmonic k hp v) (d.toHarmonic k hp w) := rfl

theorem hReal (t : ℝ) (v) :
    d.toHarmonic k hp (t • v) = t • d.toHarmonic k hp v :=
  ((d.toHarmonic k hp).restrictScalars ℝ).map_smul t v

theorem quaternionic :
    IsHyperkahlerTangent J x (d.native k hp H).A (d.native k hp H).B
      (d.native k hp H).metric where
  add_left u v w := by simp only [native_metric,map_add,LinearMap.add_apply]
  smul_left t v w := by simp only [native_metric,hReal,map_smul,LinearMap.smul_apply,smul_eq_mul]
  add_right u v w := by simp only [native_metric,map_add]
  smul_right t v w := by simp only [native_metric,hReal,map_smul,smul_eq_mul]
  symmetric v w := g_symm P c _ _
  positive v hv := g_pos P c ((map_ne_zero_iff _ (d.toHarmonic k hp).injective).mpr hv)
  A_square v := by
    apply (d.toHarmonic k hp).injective
    rw [native_A,native_A,A_sq,map_neg]
  B_square v := by
    apply (d.toHarmonic k hp).injective
    rw [native_B,native_B,B_sq,map_neg]
  anticommute v := by
    apply (d.toHarmonic k hp).injective
    rw [native_B,native_A,BA,map_neg,native_A,native_B,AB]
  A_orthogonal v w := by rw [native_metric,native_A,native_A,g_A P c,native_metric]
  B_orthogonal v w := by rw [native_metric,native_B,native_B,g_B P c,native_metric]

end JointTangent

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
