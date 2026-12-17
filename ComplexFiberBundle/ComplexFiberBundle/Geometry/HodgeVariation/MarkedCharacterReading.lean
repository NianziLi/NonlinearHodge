import ComplexFiberBundle.Geometry.HodgeVariation.ResidualSemisimpleReconstruction
import ComplexFiberBundle.Geometry.HodgeVariation.CharacterChartOverlap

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

def character (hE : ContDiffAt ℝ 2 E (0,0)) (ha : DifferentiableAt ℝ a 0) :
    CharacterChart Drel M W where
  rate := (LinearMap.snd ℝ M W).comp
    ((d.toProduct k).toLinearMap.comp (z.total.restrictScalars ℝ))
  energy := E
  baseI := i
  fiberA := a
  smoothE := hE
  smoothA := ha

theorem vertical_rate (hE : ContDiffAt ℝ 2 E (0,0)) (ha : DifferentiableAt ℝ a 0)
    (v : NativeVertical Drel x) :
    (d.character k z (i := i) hE ha).rate v.val =
      k.coord (d.toHarmonic k hp (z.vert v)) := by
  change (d.toProduct k (z.total v.val)).2 = _
  erw [z.vertical,d.vertical_product k hp]

theorem character_reads (hE : ContDiffAt ℝ 2 E (0,0)) (ha : DifferentiableAt ℝ a 0)
    (hA : ∀ v, a 0 (k.coord v) = k.coord (A P v))
    {s : NativeReconstruction Drel x} (hs : d.MarkedData k hp z s) :
    (d.character k z (i := i) hE ha).Reads s where
  stationary := hs.flat
  rotation v := by
    erw [d.vertical_rate k hp z,d.vertical_rate k hp z,hs.adjoint]
    exact (hA _).symm
  metric v w := by
    erw [hs.metric,d.vertical_rate k hp z,d.vertical_rate k hp z,hs.adjoint]
    have h := hp (d.toHarmonic k hp (z.vert v))
      (A P (d.toHarmonic k hp (z.vert w)))
    rw [omegaA,g_A P c] at h
    exact h.symm

end JointTangent

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
