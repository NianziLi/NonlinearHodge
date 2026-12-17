import ComplexFiberBundle.Geometry.HodgeVariation.JointEnergyBranch
import ComplexFiberBundle.Geometry.HodgeVariation.MixedEnergyPullback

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

open ProductVariation
namespace Coordinates
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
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

open OrbitDefect.JointReal OrbitDefect.Unramified

variable {Ω B E : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {O : FiniteSlices Ω} {i : O.I} {p' : Ω → B} {N₁ : ComplexBase B}
    {σ : Coord (O.d i) → E}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Qw : W → Principal g₀ j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}
    {c₁ : ∀ w, HitchinConnection (Pw w) (Dw w)}
    (N₀ : Partition j)
    (τ : K'.JointReading (c₁ 0))
    (g₁ : ProductGerm.FiberCoordinates B' s b')
    (t : O.TangentData i p' N₁ (c₁ 0) σ)
    (T₀ : W ≃L[ℝ] Coord g₁.n)
    {F₀' : Coord C'.D.dim → Coord (O.d i)}
    {χ₀ : Coord (O.d i) → Coord g₁.n}
    {R : Coord C'.D.dim → Coord C'.D.dim}

local notation "M₁" => Coord (N₁.dim (p' (O.label i 0)))
local notation "Π₁" => O.baseExpression i p' N₁

variable (Φ : Coord (𝒜.baseDimension r) × W → Coord C'.D.dim)
    (e₁ : Coord (𝒜.baseDimension r) × W → ℝ)

def RelativeOrthogonal (q : τ.Lift) : Prop :=
  ∀ μ, ∀ u : Coord (𝒜.baseDimension r) × W, fderiv ℝ Φ 0 u = q.val μ →
    ∀ w : W, energyLeviTwoForm e₁ (teichI (𝒜.baseDimension r)) (characterI T₀) (0,0) u (0,w) = 0

theorem relative_orthogonal {F : Family M₁ j} {m : Coord (𝒜.baseDimension r) → M₁}
    (ha : AlignedProduct N₀ τ g₁ t T₀ F χ₀ R)
    (df : DifferentiableAt ℂ F₀' a'.val)
    (ht : ∀ v, τ.total v = t.d (fderiv ℂ F₀' a'.val v))
    (hΦ : Φ 0 = a'.val) (hD : DifferentiableAt ℝ Φ 0)
    (hbij : Function.Bijective (fderiv ℝ Φ 0))
    (h₀ : F₀' a'.val = 0)
    (hm : AnalyticAt ℂ m 0) (hm₀ : m 0 = 0)
    (hread : ∀ᶠ z in 𝓝 0,
      Π₁ (F₀' (Φ z)) - Π₁ 0 = m z.1 ∧ χ₀ (F₀' (Φ z)) = T₀ z.2)
    (he : e₁ =ᶠ[𝓝 (0,0)] productEnergy N₀ (harmonicPoint F c₁) ∘ Prod.map m id) :
    ∀ q, RelativeOrthogonal τ g₁ T₀ Φ e₁ q ↔ τ.Orthogonal q := by
  obtain ⟨_,k,T,_,_,dT,_,hinv,hjoint,_,hE,_,hq⟩ := ha
  let f := Prod.map m (id : W → W)
  have ff : f 0 = (0,0) := Prod.ext hm₀ rfl
  have hdf : HasFDerivAt f
      ((fderiv ℝ m 0).prodMap (ContinuousLinearMap.id ℝ W)) 0 :=
    HasFDerivAt.prodMap ((0:Coord (𝒜.baseDimension r)),(0:W))
      (hm.differentiableAt.restrictScalars ℝ).hasFDerivAt (hasFDerivAt_id _)
  have hEq : F₀' ∘ Φ =ᶠ[𝓝 0] T ∘ f := by
    have hlim : Tendsto (F₀' ∘ Φ) (𝓝 0) (𝓝 0) := by
      rw [← h₀]
      exact df.continuousAt.tendsto.comp (hΦ ▸ hD.continuousAt.tendsto)
    filter_upwards [hread,hlim.eventually hinv] with z hz h
    change T (Π₁ (F₀' (Φ z)) - Π₁ 0,T₀.symm (χ₀ (F₀' (Φ z)))) = F₀' (Φ z) at h
    rw [hz.1,hz.2,T₀.symm_apply_apply] at h
    exact h.symm
  have aux (u : Coord (𝒜.baseDimension r) × W) :
      k.joint.symm (τ.total (fderiv ℝ Φ 0 u)) = (fderiv ℝ m 0 u.1,u.2) := by
    have d₁ : HasFDerivAt F₀' ((fderiv ℂ F₀' a'.val).restrictScalars ℝ) (Φ 0) := by
      rw [hΦ]
      exact df.hasFDerivAt.restrictScalars ℝ
    have d₂ : HasFDerivAt T (fderiv ℝ T (0,0)) (f 0) := by
      rw [ff]
      exact (dT.differentiableAt (by simp)).hasFDerivAt
    have he' := DFunLike.congr_fun ((d₁.comp 0 hD.hasFDerivAt).unique
      ((d₂.comp 0 hdf).congr_of_eventuallyEq hEq)) u
    change fderiv ℂ F₀' a'.val (fderiv ℝ Φ 0 u) = fderiv ℝ T (0,0) (fderiv ℝ m 0 u.1,u.2) at he'
    rw [ht,he',hjoint,k.joint.symm_apply_apply]

  intro q
  rw [← hq q]
  constructor
  · intro h μ w
    obtain ⟨u,hu⟩ := hbij.2 (q.val μ)
    have hh := h μ u hu w
    rw [mixed_energy_germ_real T₀ hm hm₀ hE he,← aux,hu] at hh
    exact hh
  · intro h μ u hu w
    rw [mixed_energy_germ_real T₀ hm hm₀ hE he,← aux,hu]
    exact h μ w

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
