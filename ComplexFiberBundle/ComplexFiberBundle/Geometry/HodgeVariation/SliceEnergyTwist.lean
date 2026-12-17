import ComplexFiberBundle.Geometry.HodgeVariation.QuotientEnergyRates
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedPotential
import ComplexFiberBundle.Geometry.HodgeVariation.SliceHarmonicNorm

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



variable {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀]
    (T₀ : W ≃L[ℝ] W₀)
    {Y₀ : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀]
    {y : Y₀} {θ : Y₀ ≃ₗ[ℂ] SemiharmonicTangent (c₁ 0)}
    {χ₀ : Y₀ → W₀} {ψ : W₀ → Coord B'.D.dim} {F₀' : Coord C'.D.dim → Y₀}



variable {R : Coord C'.D.dim → Coord C'.D.dim}

/-- The twist in a given actual product chart. The first operator is
characterized by the specialization of the Rees derivative, and the
horizontal lift by the Levi form of the harmonic norm. -/
def EnergyTwist (i : M →L[ℝ] M) (R : Coord C'.D.dim → Coord C'.D.dim) : Prop :=
    (∃! T, τ.IsResidual T) ∧
    (∃! q, quotientOrthogonal N₀ K₁ k τ i (characterI T₀) q) ∧
    ∃ β : ↥(verticalTangent B' s b') ≃ₗ[ℂ] LinearMap.ker τ.π,
      (∀ u v, g (Pw 0) (τ.harmonic (β (τ.coordinate u))) (τ.harmonic (β (τ.coordinate v))) =
        g (Pw 0) u v) ∧
      (∀ v, signedDifferential (c₁ 0) (τ.total v) = 0 ↔ (fderiv ℝ K'.Z a'.val v).2 = 0) ∧
      ∀ μ, HasDerivAt (K'.arc R μ) (τ.gm.val μ) 0 ∧
        (∀ v, fderiv ℝ K'.Z a'.val v = (μ,0) ↔ v = τ.gm.val μ) ∧
        τ.harmonic (τ.antiholomorphic μ) = I • A (Pw 0) (τ.harmonic (τ.ks μ)) ∧
        τ.harmonic (τ.ks μ) = -(I • A (Pw 0) (τ.harmonic (τ.antiholomorphic μ))) ∧
        ∀ q, quotientOrthogonal N₀ K₁ k τ i (characterI T₀) q →
          τ.ks μ = (2 * Real.sqrt 2)⁻¹ •
            β (τ.fiberVelocity (Splittings.difference q τ.gm μ))

theorem slice_energy_twist
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hf : k.Potential (productEnergy N₀ (harmonicPoint F c₁)) i (characterI T₀) →
      ∀ ξ : RealTangent j, HasHarmonicTheta (Pw 0) ξ → ∀ v : V (Pw 0),
      HasDerivAt (fun t : ℝ => hamiltonian Pw ξ (t • k.coord v))
        (omegaB (centralPair (Qw 0) (Pw 0)) (thetaClass (centralPair (Qw 0) (Pw 0)) ξ)
          (toClass (Pw 0) v)) 0)
    (h : τ.Slice F₀' θ y χ₀ ψ)
    (hψ : Function.Injective (fderiv ℂ ψ (χ₀ y)))
    (T : M × W → Y₀) (ht : T (0,0) = y) (hd : ContDiffAt ℝ ∞ T (0,0))
    (he : χ₀ ∘ T =ᶠ[𝓝 (0,0)] T₀ ∘ Prod.snd)
    (hm : ∀ v, θ (fderiv ℝ T (0,0) v) = k.joint v)
    (ν : characterTangent (oppositeData (Pw 0)) ≃ₗ[ℂ] W₀)
    (hν : SliceRates (c₁ 0) θ χ₀ y ν)
    (hfixed : FixedHitchinPotential (Q := Qw 0) (Pw 0) ν
      (fun z => fixedNorm N₀ (Pw (T₀.symm z))))
    {a : Y₀ → ι → ℂ → L} {b : Y₀ → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (ha : RegularField j y a) (hb' : RegularAdjoint j y b)
    (hs : ∀ᶠ v in 𝓝 (0,0), ReadsSolution F c₁ (a ∘ T)
      ((fun u i z => b u i z (a u i z)) ∘ T) v)
    (hR : K'.Retracts R) :
    coversBase (harmonicPoint F c₁) ∧
    ContDiffAt ℝ 2 (productEnergy N₀ (harmonicPoint F c₁)) (0,0) ∧
    EnergyTwist N₀ (harmonicPoint F c₁) k τ T₀ i R := by
  obtain ⟨hk,hE⟩ := slice_harmonic_norm N₀ ht hd ha hb' hs
  have hT := hd.differentiableAt (by simp)
  have hp := marked_potential (i := i) N₀ (harmonicPoint F c₁) k T₀ hk hE T ht hT he
    h.dh hm ν hν hfixed
  have hprod := product_coordinate_reading k T₀ T ht hT he h.dh hm
  exact ⟨hk,hE,energy_twist_from_rates N₀ (harmonicPoint F c₁) k τ T₀ hk hE hb hi
    hp (hf hp) h hψ hprod ν hν hR⟩
end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
