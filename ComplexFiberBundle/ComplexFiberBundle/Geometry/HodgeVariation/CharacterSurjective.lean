import ComplexFiberBundle.Geometry.HodgeVariation.MarkedTangentDescent
import ComplexFiberBundle.Geometry.HodgeVariation.MeasuredDifferential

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


include hp in
theorem character_surjective (hE : ContDiffAt ℝ 2 E (0,0)) (ha : DifferentiableAt ℝ a 0) :
    Function.Surjective ((d.character k z (i := i) hE ha).vertical x) := by
  intro w
  obtain ⟨v,rfl⟩ := k.coord_onto w
  obtain ⟨v,rfl⟩ := (d.toHarmonic k hp).surjective v
  obtain ⟨v,rfl⟩ := z.vert.surjective v
  exact ⟨v,d.vertical_rate k hp z hE ha _⟩

end JointTangent
namespace JointTangent
variable {Drel : HiggsMorphisms.Object S} {x : Drel.total.carrier}
    {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q : CharacterChart Drel M W}

theorem FromHitchin.surjective (h : FromHitchin Drel x q) :
    Function.Surjective (q.vertical x) := by
  cases h with
  | marked N₀ K₁ k B₀ R hm hk hE hb hi hp hf ha hd cover inv d hθ hr =>
    exact d.character_surjective k hp (VerticalChange.ofFiberInverse cover inv) hE hd

theorem HasLocalModel.surjective (h : HasLocalModel Drel x q) :
    Function.Surjective (q.vertical x) := by
  obtain ⟨U,F,y,p,q₀,h₀,rfl,_⟩ := h
  intro w
  obtain ⟨v,rfl⟩ := h₀.surjective w
  obtain ⟨v,rfl⟩ := p.vert.surjective v
  exact ⟨v,congrArg q₀.rate (p.vertical v)⟩

end JointTangent

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
