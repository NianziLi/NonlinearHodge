import ComplexFiberBundle.Geometry.HodgeVariation.QuotientComplexEnergy
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedDeRhamCoordinates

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




variable (g₀' : ProductGerm.FiberCoordinates B' s b')
    (T₀ : W ≃L[ℝ] Coord g₀'.n)
    {Y₀ : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀]
    {y : Y₀} {θ : Y₀ ≃ₗ[ℂ] SemiharmonicTangent (c₁ 0)}
    {χ₀ : Y₀ → Coord g₀'.n} {F₀' : Coord C'.D.dim → Y₀}

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [FiniteDimensional ℝ W] in
theorem read_marked_product
    (T : M × W → Y₀) (ht : T (0,0) = y) (hd : DifferentiableAt ℝ T (0,0))
    (h₀ : χ₀ y = 0) (hf : DifferentiableAt ℝ χ₀ y)
    (he : ∀ᶠ z in 𝓝 ((0,0) : M × W), g₀'.value (χ₀ (T z)) = g₀'.value (T₀ z.2))
    (hm : ∀ v, θ (fderiv ℝ T (0,0) v) = k.joint v) (v : M × W) :
    fderiv ℝ χ₀ y (θ.symm (k.joint v)) = T₀ v.2 := by
  have hχ : Tendsto (χ₀ ∘ T) (𝓝 ((0,0) : M × W)) (𝓝 0) := by
    have hh : ContinuousAt χ₀ (T (0,0)) := by rw [ht]; exact hf.continuousAt
    simpa only [Function.comp_apply,ht,h₀] using (hh.comp hd.continuousAt).tendsto
  have hT : Tendsto (T₀ ∘ Prod.snd) (𝓝 ((0,0) : M × W)) (𝓝 0) := by
    simpa using (T₀.continuous.comp continuous_snd).tendsto ((0,0) : M × W)
  obtain ⟨U,hU,hI⟩ := g₀'.value_injective
  refine product_coordinate_reading k T₀ T ht hd ?_ hf hm v
  filter_upwards [hχ.eventually hU,hT.eventually hU,he] with z h₁ h₂ h₃
  exact hI h₁ h₂ h₃

/-- With an actual fixed-fiber character chart it suffices to compare
the marked flat classes in the relative and universal products. -/
theorem marked_energy_twist
    (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hp : k.Potential (productEnergy N₀ K₁) i (characterI T₀))
    (hf : ChartComparison (c₁ := c₁) k pr hc χ)

    (hy : F₀' a'.val = y) (hF : DifferentiableAt ℂ F₀' a'.val)
    (ht : ∀ v, τ.total v = θ (fderiv ℂ F₀' a'.val v))
    (h₀ : χ₀ y = 0) (hχ : DifferentiableAt ℝ χ₀ y)
    (hr : ∀ᶠ u in 𝓝 a', ∀ hu : (H' (C'.c u)).val.val.1 ∈ N'.domain,
      g₀'.value (χ₀ (F₀' u.val)) = markedClass N' (H' (C'.c u)).val hu)
    (T : M × W → Y₀) (ht₀ : T (0,0) = y) (hd : DifferentiableAt ℝ T (0,0))
    (he : ∀ᶠ z in 𝓝 ((0,0) : M × W), g₀'.value (χ₀ (T z)) = g₀'.value (T₀ z.2))
    (hm : ∀ v, θ (fderiv ℝ T (0,0) v) = k.joint v)
    (ν : characterTangent (oppositeData (Pw 0)) ≃ₗ[ℂ] Coord g₀'.n)
    (hν : SliceRates (c₁ 0) θ χ₀ y ν)
    {R : Coord C'.D.dim → Coord C'.D.dim} (hR : K'.Retracts R) :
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
            β (τ.fiberVelocity (Splittings.difference q τ.gm μ)) := by

  have hu : DifferentiableAt ℂ g₀'.ψ (χ₀ y) := by
    rw [h₀]; exact g₀'.h.differentiableAt
  have h : τ.Slice F₀' θ y χ₀ g₀'.ψ :=
    τ.from_marked_classes g₀'.value hy hF ht hχ hu (by rw [h₀];exact g₀'.value_spec) hr
  have hψ : Function.Injective (fderiv ℂ g₀'.ψ (χ₀ y)) := by rw [h₀]; exact g₀'.regular
  have hp' := read_marked_product k g₀' T₀ T ht₀ hd h₀ hχ he hm
  exact complex_energy_twist N₀ K₁ k τ T₀ hk hE hb hi hp hf h hψ hp' ν hν hR

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
