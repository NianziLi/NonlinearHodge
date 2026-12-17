import ComplexFiberBundle.Geometry.HodgeVariation.QuotientEnergyLift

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


/-- The horizontal map is the derivative of the exact section of
the normalized Gauss–Manin map. The Higgs map is characterized by the Rees residue. The second
connection is determined by the actual energy Levi pairing on the
marked covering product. Both maps take their values in the tangent
of the original quotient chart. -/
theorem quotient_energy_twist
    (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hp : k.Potential (productEnergy N₀ K₁) i a)
    (hf : ChartComparison (c₁ := c₁) k pr hc χ) (ha : Rotation (c₁ := c₁) k a)
    (hd : DifferentiableAt ℝ a 0)

    (hξ : ∀ b, ∃ (w : semiharmonicTriples (Pw 0)) (ζ : Sec (Qw 0).adjoint),
      tangentClass (c₁ 0) w = k.lift b ∧ Correction (oppositeTriple w) ζ)
    {R : Coord C'.D.dim → Coord C'.D.dim} (hR : K'.Retracts R) (ht : τ.Corrections) :
    (∃! T, τ.IsResidual T) ∧ (∃! q, quotientOrthogonal N₀ K₁ k τ i a q) ∧
    (∀ v w, τ.representativeRate w = I • τ.representativeRate v ↔ τ.beta w = I • τ.beta v) ∧
    (∀ u v, g (Pw 0) (τ.harmonic (τ.beta (τ.coordinate u))) (τ.harmonic (τ.beta (τ.coordinate v))) =
      g (Pw 0) u v) ∧
    (∀ v, signedDifferential (c₁ 0) (τ.total v) = 0 ↔ (fderiv ℝ K'.Z a'.val v).2 = 0) ∧
    ∀ μ, HasDerivAt (K'.arc R μ) (τ.gm.val μ) 0 ∧
      (∀ v, fderiv ℝ K'.Z a'.val v = (μ,0) ↔ v = τ.gm.val μ) ∧
      τ.harmonic (τ.antiholomorphic μ) = I • A (Pw 0) (τ.harmonic (τ.ks μ)) ∧
      τ.harmonic (τ.ks μ) = -(I • A (Pw 0) (τ.harmonic (τ.antiholomorphic μ))) ∧
      ∀ q, quotientOrthogonal N₀ K₁ k τ i a q →
        τ.ks μ = (2 * Real.sqrt 2)⁻¹ •
          τ.beta (τ.fiberVelocity (Splittings.difference q τ.gm μ)) := by
  have hs (b) : signedDifferential (c₁ 0) (k.lift b) = 0 := by
    obtain ⟨w,ζ,hw,hζ⟩ := hξ b
    exact signed_stationary_of_correction (c₁ 0) hw hζ
  have eq := quotient_energy_iff N₀ K₁ k τ hk hE hb hi hp hf ha hd hs ht
  obtain ⟨hu,⟨q,hq,h₀⟩,hc₀,hm,hz,htw⟩ := τ.quotient_twist hR ht
  refine ⟨hu,⟨q,(eq q).mpr hq,fun q' h => h₀ _ ((eq q').mp h)⟩,hc₀,hm,hz,?_⟩
  intro μ
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := htw μ
  exact ⟨h₁,h₂,h₃,h₄,fun q' h => h₅ q' ((eq q').mp h)⟩

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
