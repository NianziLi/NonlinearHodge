import ComplexFiberBundle.Geometry.HodgeVariation.QuotientTwistedSimpson
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeSignedEnergy
import ComplexFiberBundle.Geometry.Energy.CoarseHorizontal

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


open NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue
open ComplexFiberBundle.Geometry.HodgeVariation.SignedFiber
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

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



namespace Coordinates

open ProductVariation

variable {Qw : W → Principal g₀ j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}
    {c₁ : ∀ w, HitchinConnection (Pw w) (Dw w)}
    {F : Family M j} (N₀ : Partition j)
    (K₁ : ∀ w, M → Parametric.Point F (c₁ w))
variable (k : ProductCoordinates (c₁ 0) M W)

open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
variable {Z₀ E₀ F₀ ι₀ ι₁ ι₂ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀] [FiniteDimensional ℂ Z₀]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]
    {A₀ : OrbitDefect.Atlas Y E₀ X G ι₀} {D₀ : OrbitDefect.Charts X (Fin 2 → ℝ) ι₁}
    {H₀ : OrbitDefect.Charts G Z₀ ι₂} {e₀ : ι₂}
    {pr : OrbitDefect.Principal A₀ D₀ H₀} {hc : OrbitDefect.ComplexSemisimple H₀ e₀}
    {χ : GeometricChart (OrbitDefect.Marked.fixed F₀ A₀ j.e H₀ e₀)}



open DeRhamCharts.DifferentialModuli DeRhamCharts.DifferentialModuli.Comparison
open NzLean.VariationNonabelianHodgeStructure NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
variable {Y' S G' : Type*} [TopologicalSpace Y'] [TopologicalSpace S]
    [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    {n' : ℕ} {e : OpenPartialHomeomorph G' (Coord n')}
    {f : Y' → S} {𝒜 : SmoothProjectiveCurves f} {L' : ComplexLieChart e}
    {D' : Type*} {plots : Plots D'} {U : Set S} {s : S}
    {N' : MarkedNeighborhood 𝒜 s} {H' : D' ≃ Part L' 𝒜 U}
    {C' : GeometricChart plots} {a' : C'.D.Pts}
    {B' : QuotientChart L' (curveCoordinates 𝒜)} {b' : B'.D.Pts} {r : S}
    {K' : ProductGerm H' (flatProduct N' L').product C' a' B' b' r}
    (τ : K'.JointReading (c₁ 0))

def quotientOrthogonal (i : M →L[ℝ] M) (a : W → W →L[ℝ] W) (q : τ.Lift) : Prop :=
  ∀ μ, ∀ w : W,
    energyLeviTwoForm (productEnergy N₀ K₁) i a (0,0)
      (k.joint.symm (τ.total (q.val μ))) (0,w) = 0

theorem quotient_energy_iff
    (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hp : k.Potential (productEnergy N₀ K₁) i a)
    (hf : ChartComparison (c₁ := c₁) k pr hc χ) (ha : Rotation (c₁ := c₁) k a)
    (hd : DifferentiableAt ℝ a 0)
    (hs : ∀ b, signedDifferential (c₁ 0) (k.lift b) = 0)

    (ht : τ.Corrections) (q : τ.Lift) :
    quotientOrthogonal N₀ K₁ k τ i a q ↔ τ.Orthogonal q := by

  have H := has_theta k hs
  have cmp (μ : Coord (𝒜.baseDimension r)) (v : V (Pw 0)) :
      energyLeviTwoForm (productEnergy N₀ K₁) i a (0,0)
        (k.joint.symm (τ.total (q.val μ))) (0,k.coord v) =
        levi (Pw 0) (τ.harmonic (τ.ks μ))
          (-τ.harmonic (Splittings.difference q τ.gm μ)) v := by
    have hl : τ.total (τ.gm.val μ) = k.lift (τ.base μ) := by
      apply signed_pair_injective (c₁ 0)
      exact Prod.ext ((τ.lift_base μ).trans (k.lift_proj _).symm)
        ((τ.stationary ht μ).trans (hs _).symm)
    let δ : LinearMap.ker τ.π := Splittings.difference q τ.gm μ
    have he : τ.total (τ.gm.val μ) - τ.total (q.val μ) =
        (Product.verticalMap (c₁ 0) (τ.harmonic δ)).val := by
      rw [← map_sub]
      apply sliceCoordinates_injective (c₁ 0)
      exact (τ.test δ _).mp rfl
    have hq : k.joint.symm (τ.total (q.val μ)) =
        (k.base.symm (τ.base μ),k.coord (-τ.harmonic δ)) := by
      apply k.joint.injective
      rw [k.joint.apply_symm_apply,map_neg,k.joint_sub,← hl,← he,sub_sub_cancel]
    have hθ : τ.harmonic (τ.ks μ) =
        theta (Pw 0) ((baseEquiv j).symm (τ.base μ)) (H _) := by
      apply (τ.test _ _).mpr
      rw [theta_spec _ (H _),theta_eq]
      exact τ.ks_reading μ
    rw [hq,pairing N₀ K₁ k hk hE hb hi hp H hf ha hd,
      k.base.apply_symm_apply,hθ]
    unfold againstVertical mixedLevi
    dsimp only
    rw [mixed_harmonic _ (H _),mixed_harmonic _ (H _)]
    rfl
  constructor
  · intro h μ v
    rw [← cmp μ v]
    exact h μ _
  · intro h μ w
    obtain ⟨v,rfl⟩ := k.coord_onto w
    rw [cmp μ v]
    exact h μ v

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
