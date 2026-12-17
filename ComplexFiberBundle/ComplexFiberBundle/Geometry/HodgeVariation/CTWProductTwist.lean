import ComplexFiberBundle.Geometry.HodgeVariation.SliceEnergyTwist
import ComplexFiberBundle.Geometry.HodgeVariation.CTWRealProduct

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
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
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

def teichI (n : ℕ) : Coord n →L[ℝ] Coord n :=
  (I • ContinuousLinearMap.id ℂ (Coord n)).restrictScalars ℝ


def ProductTwist (F : Family M₁ j) (χ₀ : Coord (O.d i) → Coord g₁.n)
    (R : Coord C'.D.dim → Coord C'.D.dim) : Prop :=
  ∃ (k : ProductCoordinates (c₁ 0) M₁ W) (T : M₁ × W → Coord (O.d i)),
    (∀ m, k.base m = t.k m) ∧
    T (0,0) = 0 ∧ ContDiffAt ℝ ∞ T (0,0) ∧
    (∀ᶠ z in 𝓝 (0,0), Π₁ (T z) = Π₁ 0 + z.1 ∧ χ₀ (T z) = T₀ z.2) ∧
    (∀ᶠ y in 𝓝 0, T (Π₁ y - Π₁ 0,T₀.symm (χ₀ y)) = y) ∧
    (∀ v, t.d (fderiv ℝ T (0,0) v) = k.joint v) ∧
    coversBase (harmonicPoint F c₁) ∧
    ContDiffAt ℝ 2 (productEnergy N₀ (harmonicPoint F c₁)) (0,0) ∧
    EnergyTwist N₀ (harmonicPoint F c₁) k τ T₀ (teichI _) R

theorem product_twist {F : Family M₁ j}
    (hp : N₁.plots (O.dom i) (p' ∘ O.w i))
    (hst : ∀ s : Sec (Qw 0).adjoint, gaugeD (Pw 0) s = 0 → s = 0)
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = t.k m)
    (hy : F₀' a'.val = 0) (hF : DifferentiableAt ℂ F₀' a'.val)
    (ht : ∀ v, τ.total v = t.d (fderiv ℂ F₀' a'.val v))
    (h₀ : χ₀ 0 = 0) (hχ : ContDiffAt ℝ ∞ χ₀ 0)
    (hr : ∀ᶠ u in 𝓝 a', ∀ hu : (H' (C'.c u)).val.val.1 ∈ N'.domain,
      g₁.value (χ₀ (F₀' u.val)) = markedClass N' (H' (C'.c u)).val hu)
    (ν : characterTangent (oppositeData (Pw 0)) ≃ₗ[ℂ] Coord g₁.n)
    (hν : SliceRates (c₁ 0) t.d χ₀ 0 ν)
    (hfixed : FixedHitchinPotential (Q := Qw 0) (Pw 0) ν
      (fun z => fixedNorm N₀ (Pw (T₀.symm z))))
    {a : Coord (O.d i) → ι → ℂ → L}
    {b : Coord (O.d i) → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (ha : RegularField j 0 a) (hb' : RegularAdjoint j 0 b)
    (hs : ∀ᶠ y in 𝓝 0, ReadsSolution F c₁ (fun _ => a y)
      (fun _ i z => b y i z (a y i z)) (Π₁ y - Π₁ 0,T₀.symm (χ₀ y)))
    (hf : ∀ (k : ProductCoordinates (c₁ 0) M₁ W) (T : M₁ × W → Coord (O.d i)),
      T (0,0) = 0 → ContDiffAt ℝ ∞ T (0,0) →
      (∀ᶠ z in 𝓝 (0,0), Π₁ (T z) = Π₁ 0 + z.1 ∧ χ₀ (T z) = T₀ z.2) →
      (∀ v, t.d (fderiv ℝ T (0,0) v) = k.joint v) →
      k.Potential (productEnergy N₀ (harmonicPoint F c₁)) (teichI _) (characterI T₀) →
      ∀ ξ : RealTangent j, HasHarmonicTheta (Pw 0) ξ → ∀ v : V (Pw 0),
        HasDerivAt (fun t : ℝ => hamiltonian Pw ξ (t • k.coord v))
          (omegaB (centralPair (Qw 0) (Pw 0)) (thetaClass (centralPair (Qw 0) (Pw 0)) ξ)
            (toClass (Pw 0) v)) 0)
    (hR : K'.Retracts R) :
    ProductTwist N₀ τ g₁ t T₀ F χ₀ R := by
  have hu : DifferentiableAt ℂ g₁.ψ (χ₀ 0) := by
    rw [h₀]; exact g₁.h.differentiableAt
  have h : τ.Slice F₀' t.d 0 χ₀ g₁.ψ :=
    τ.from_marked_classes g₁.value hy hF ht (hχ.differentiableAt (by simp)) hu
      (by rw [h₀]; exact g₁.value_spec) hr
  have hψ : Function.Injective (fderiv ℂ g₁.ψ (χ₀ 0)) := by rw [h₀]; exact g₁.regular
  obtain ⟨k,T,hbase,hi,ht₀,hd,hπ,he,_,hinv,hm⟩ :=
    ctw_product τ g₁ t T₀ hp hst h h₀ hχ
  have hp' : ∀ᶠ z in 𝓝 (0,0), Π₁ (T z) = Π₁ 0 + z.1 ∧ χ₀ (T z) = T₀ z.2 :=
    hπ.and he
  refine ⟨k,T,hbase,ht₀,hd,hp',hinv,hm,?_⟩
  refine slice_energy_twist (F := F) (i := teichI _) N₀ k τ T₀
    (fun m => (hb m).trans (hbase m).symm) hi (hf k T ht₀ hd hp' hm)
    h hψ T ht₀ hd he hm ν hν hfixed ha hb' ?_ hR
  have hT : Tendsto T (𝓝 (0,0)) (𝓝 0) := by
    simpa only [ht₀] using hd.continuousAt.tendsto
  filter_upwards [hT.eventually hs,hp'] with z hz hcomp
  have hcoord : (Π₁ (T z) - Π₁ 0,T₀.symm (χ₀ (T z))) = z := by
    rw [hcomp.1,hcomp.2,add_sub_cancel_left,T₀.symm_apply_apply]
  rw [hcoord] at hz
  exact hz

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
