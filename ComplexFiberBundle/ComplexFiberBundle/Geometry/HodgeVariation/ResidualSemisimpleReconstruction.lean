import ComplexFiberBundle.Geometry.HodgeVariation.ResidualKodairaSpencer
import ComplexFiberBundle.Geometry.HodgeVariation.ReconstructionDetectsHiggs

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


/-- Local semisimple step of Theorem 6.32 with section convention
Φ=−2iη. The type derivatives select exactly one vertical-valued linear
operator. The full reconstruction holds precisely for this operator.
The geometric construction and gluing of the marked comparisons for
an arbitrary curve family are not asserted here. -/
theorem residualSemisimpleReconstruction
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
    (d : JointTangent J (f x) (c₁ 0)) (hθ : d.IsTheta) :
    let z := VerticalChange.ofFiberInverse cover inv
    (∃! θ : S.model →ₗ[ℂ] NativeVertical Drel x, ∀ μ, d.IsSectionResidue z μ (θ μ)) ∧
    (∃! s, d.MarkedData k hp z s) ∧
    ∀ s, d.MarkedData k hp z s →
      (s.Laws ↔ ∀ μ, d.IsSectionResidue z μ (verticalHiggs Drel x μ)) := by
  let z := VerticalChange.ofFiberInverse cover inv
  let H := k.has_theta B₀ R hm
  let r := d.native k hp H
  have hs : k.Symplectic (productEnergy N₀ K₁) i a (k.corrected H) :=
    (symplectic_iff N₀ K₁ k hk hE hb hi hp hf ha hd H _).mpr rfl
  have he (s) : d.MarkedData k hp z s ↔ z.Matches r s := d.data_iff k hp H z hs s
  obtain ⟨σ⟩ := VerticalChange.reference Drel x
  refine ⟨d.unique_residual_field k hp H z,⟨z.pull σ r,(he _).mpr (z.pull_match _ _),
    fun s h => z.unique_match σ r s ((he s).mp h)⟩,?_⟩
  intro s h
  apply (z.matches_laws_iff (d.laws k hp H B₀ R hm hθ) ((he s).mp h)).trans
  constructor
  · intro hh μ
    apply (d.residue_of_class z μ _).mpr
    change sliceCoordinates (c₁ 0) (d.total (z.total (Drel.theta x μ))) = _
    erw [hh]
    exact hθ (z.base μ)
  · intro hr
    exact d.intertwines hθ (d.reads_of_residue cover inv hr)

end JointTangent

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
