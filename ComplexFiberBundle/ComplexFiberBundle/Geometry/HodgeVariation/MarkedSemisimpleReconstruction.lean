import ComplexFiberBundle.Geometry.HodgeVariation.MarkedPullbackData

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

/-- The Kodaira–Spencer class measured after the marked comparison.
It is an equality of deformation classes. It does not specify the lift
for either connection or impose any smoothness on harmonic representatives. -/
def ReadsClass (d : JointTangent J (f x) c) (φ : ComplexManifold.HolomorphicMap S T) : Prop :=
  ∀ μ : S.model, sliceCoordinates c (d.total (holDerivative f x (Drel.theta x μ))) =
    fiberMap P (thetaAt P ((baseEquiv j).symm
      (d.base (holDerivative φ (Drel.projection x) μ))))

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem intertwines (d : JointTangent J (f x) c) (hθ : d.IsTheta)
    (hks : d.ReadsClass φ) (μ : S.model) :
    holDerivative f x (Drel.theta x μ) =
      J.theta (f x) (holDerivative φ (Drel.projection x) μ) :=
  d.total.injective (sliceCoordinates_injective c ((hks μ).trans (hθ _).symm))

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open ProductVariation
variable {Z₀ E₀ F₀ ι₀ ι₁ ι₂ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀] [FiniteDimensional ℂ Z₀]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
    {A₀ : OrbitDefect.Atlas Y E₀ X G ι₀} {D₀ : OrbitDefect.Charts X (Fin 2 → ℝ) ι₁}
    {H₀ : OrbitDefect.Charts G Z₀ ι₂} {e₀ : ι₂}
    {pr : OrbitDefect.Principal A₀ D₀ H₀} {hc : OrbitDefect.ComplexSemisimple H₀ e₀}
    {χ : GeometricChart (OrbitDefect.Marked.fixed F₀ A₀ j.e H₀ e₀)}

/-- Theorem 6.32, local semisimple calculation on the given moduli
tangents. The geometric comparison of moduli spaces and identification
of the residual KS action on a curve family remain separate inputs.
There is no assumption of a quaternionic metric, a symplectic lift,
or a twisted Simpson identity on the source or on the target. -/
theorem markedSemisimpleReconstruction
    {Qw : W → Principal g₀ j Y} {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint} {c₁ : ∀ w, HitchinConnection (Pw w) (Dw w)}
    {F : Family M j} (N₀ : Partition j) (K₁ : ∀ w, M → Parametric.Point F (c₁ w))
    (k : ProductCoordinates (c₁ 0) M W)
    {U : Transport X G} (B₀ : Frames Z N U (ofHitchin (c₁ 0)))
    (R : ReducedSurface Z N U K) (hm : k.Marked B₀ R)
    (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hp : k.Potential (productEnergy N₀ K₁) i a)
    (hf : ChartComparison (c₁ := c₁) k pr hc χ) (ha : Rotation (c₁ := c₁) k a)
    (hd : DifferentiableAt ℝ a 0)
    (cover : VerticalChange.CoveredBy Drel J φ f)
    (inv : VerticalChange.FiberInverse cover x)
    (d : JointTangent J (f x) (c₁ 0)) (hθ : d.IsTheta) (hks : d.ReadsClass φ) :
    let z := VerticalChange.ofFiberInverse cover inv
    (∃! s, d.MarkedData k hp z s) ∧ ∀ s, d.MarkedData k hp z s → s.Laws := by
  let z := VerticalChange.ofFiberInverse cover inv
  let H := k.has_theta B₀ R hm
  let r := d.native k hp H
  have hs : k.Symplectic (productEnergy N₀ K₁) i a (k.corrected H) :=
    (symplectic_iff N₀ K₁ k hk hE hb hi hp hf ha hd H _).mpr rfl
  have he (s) : d.MarkedData k hp z s ↔ z.Matches r s := d.data_iff k hp H z hs s
  have ht := VerticalChange.twistedSimpsonPullback cover inv (d.intertwines hθ hks)
    r (d.quaternionic k hp H) (d.dolbeault k hp H)
      (d.joint_equations k hp H B₀ R hm hθ)
  obtain ⟨s,h₁,h₂⟩ := ht.1
  exact ⟨⟨s,(he s).mpr h₁,fun s hs' => h₂ s ((he s).mp hs')⟩,
    fun s hs' => (ht.2 s ((he s).mp hs')).1⟩

end JointTangent

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
