import ComplexFiberBundle.Geometry.HodgeVariation.CTWProductTwist
import ComplexFiberBundle.Geometry.HodgeVariation.CanonicalCharacterTwist
import ComplexFiberBundle.Geometry.HodgeVariation.SliceHamiltonianRate
import ComplexFiberBundle.Geometry.HodgeVariation.SliceBeltramiFamily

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


def AlignedProduct (F : Family M₁ j) (χ₀ : Coord (O.d i) → Coord g₁.n)
    (R : Coord C'.D.dim → Coord C'.D.dim) : Prop :=
  τ.TwistedComparison ∧
  ∃ (k : ProductCoordinates (c₁ 0) M₁ W) (T : M₁ × W → Coord (O.d i)),
    (∀ m, k.base m = t.k m) ∧
    T (0,0) = 0 ∧ ContDiffAt ℝ ∞ T (0,0) ∧
    (∀ᶠ z in 𝓝 (0,0), Π₁ (T z) = Π₁ 0 + z.1 ∧ χ₀ (T z) = T₀ z.2) ∧
    (∀ᶠ y in 𝓝 0, T (Π₁ y - Π₁ 0,T₀.symm (χ₀ y)) = y) ∧
    (∀ v, t.d (fderiv ℝ T (0,0) v) = k.joint v) ∧
    coversBase (harmonicPoint F c₁) ∧
    ContDiffAt ℝ 2 (productEnergy N₀ (harmonicPoint F c₁)) (0,0) ∧
    EnergyTwist N₀ (harmonicPoint F c₁) k τ T₀ (teichI _) R ∧
    ∀ q, quotientOrthogonal N₀ (harmonicPoint F c₁) k τ (teichI _) (characterI T₀) q ↔
      τ.Orthogonal q

theorem aligned_product {F : Family M₁ j}
    (hp : N₁.plots (O.dom i) (p' ∘ O.w i))
    (hst : ∀ s : Sec (Qw 0).adjoint, gaugeD (Pw 0) s = 0 → s = 0)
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
    {gen : ℕ} (hg : HasGenus X gen) (h2 : 2 ≤ gen)
    (u : SliceValues (Pw 0) σ t.r) (m : SliceMotion j (Coord (O.d i)))
    (hbase : BaseReading t u m F)
    (hrep : ∀ l z, z ∈ (j.e l).target → ∀ᶠ y in 𝓝 0, Π₁ y = Π₁ 0 →
      u.intertwines m l y z ∧ ∃ A : L ≃ₗ[ℂ] L,
        (∀ p q, A ⁅p,q⁆ = ⁅A p,A q⁆) ∧
        u.pulled m l y z = A ((Pw (T₀.symm (χ₀ y))).H.a l z))
    (hR : K'.Retracts R) :
    AlignedProduct N₀ τ g₁ t T₀ F χ₀ R := by
  have hu : DifferentiableAt ℂ g₁.ψ (χ₀ 0) := by
    rw [h₀]; exact g₁.h.differentiableAt
  have h : τ.Slice F₀' t.d 0 χ₀ g₁.ψ :=
    τ.from_marked_classes g₁.value hy hF ht (hχ.differentiableAt (by simp)) hu
      (by rw [h₀]; exact g₁.value_spec) hr
  have hψ : Function.Injective (fderiv ℂ g₁.ψ (χ₀ 0)) := by rw [h₀]; exact g₁.regular
  obtain ⟨hh,hi'⟩ := slice_rates (c₁ 0) t.d χ₀ 0 ν h.dh hν
  have ht' := τ.corrections_of_slice h hψ hh
  refine ⟨τ.twisted_comparison ht' (τ.compatible h hi'),?_⟩
  have hf (k : ProductCoordinates (c₁ 0) M₁ W) (T : M₁ × W → Coord (O.d i)) :
      T (0,0) = 0 → ContDiffAt ℝ ∞ T (0,0) →
      (∀ᶠ z in 𝓝 (0,0), Π₁ (T z) = Π₁ 0 + z.1 ∧ χ₀ (T z) = T₀ z.2) →
      (∀ v, t.d (fderiv ℝ T (0,0) v) = k.joint v) →
      k.Potential (productEnergy N₀ (harmonicPoint F c₁)) (teichI _) (characterI T₀) →
      ∀ ξ : RealTangent j, HasHarmonicTheta (Pw 0) ξ → ∀ v : V (Pw 0),
        HasDerivAt (fun t : ℝ => hamiltonian Pw ξ (t • k.coord v))
          (omegaB (centralPair (Qw 0) (Pw 0)) (thetaClass (centralPair (Qw 0) (Pw 0)) ξ)
            (toClass (Pw 0) v)) 0 := by
    intro ht₀ hd he hm hp'
    refine chart_rate_of_slice k hg h2 hp' ht₀ (hd.differentiableAt (by simp)) t.d hm
      t.hσ t.hd u m ?_
    intro l z hz
    have hlim' : Tendsto (fun w : W => ((0:M₁),w)) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hlim : Tendsto (fun w : W => T (0,w)) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def,ht₀] using hd.continuousAt.tendsto.comp hlim'
    filter_upwards [hlim.eventually (hrep l z hz),hlim'.eventually he] with w hw hw'
    have eq : Π₁ (T (0,w)) = Π₁ 0 := hw'.1.trans (add_zero _)
    have hw₀ := hw eq
    rw [hw'.2,T₀.symm_apply_apply] at hw₀
    exact hw₀
  have hb (p : M₁) : baseEquiv j (classOf (direction F p)) = t.k p := by
    obtain ⟨k,T,hb,_,ht₀,hd,hπ,_,_,_,hm⟩ := ctw_product τ g₁ t T₀ hp hst h h₀ hχ
    exact (beltrami_family_direction t u m F hbase k T ht₀ hd hπ hm p).trans (hb p)
  obtain ⟨k,T,hb₁,ht₀,hd,he,hi,hm,hk,hE,hp₀⟩ := product_twist N₀ τ g₁ t T₀ hp hst
    hb hy hF ht h₀ hχ hr ν hν hfixed ha hb' hs hf hR
  refine ⟨k,T,hb₁,ht₀,hd,he,hi,hm,hk,hE,hp₀,?_⟩
  have he' : χ₀ ∘ T =ᶠ[𝓝 (0,0)] T₀ ∘ Prod.snd := he.mono (fun _ h => h.2)
  have hT := hd.differentiableAt (by simp)
  have hpot := marked_potential (i := teichI _) N₀ (harmonicPoint F c₁) k T₀ hk hE T
    ht₀ hT he' h.dh hm ν hν hfixed
  have hprod := product_coordinate_reading k T₀ T ht₀ hT he' h.dh hm
  have hξ (b) : ∃ (w : semiharmonicTriples (Pw 0)) (ζ : Sec (Qw 0).adjoint),
      tangentClass (c₁ 0) w = k.lift b ∧ Correction (oppositeTriple w) ζ := by
    obtain ⟨w,hw⟩ := tangentClass_surjective (c₁ 0) (k.lift b)
    obtain ⟨ζ,hζ⟩ := hh w (by rw [hw]; exact (hprod (k.base.symm b,0)).trans (map_zero T₀))
    exact ⟨w,ζ,hw,hζ⟩
  have e (u : V (Pw 0)) :
      fderiv ℝ χ₀ 0 (t.d.symm (intoKernel (c₁ 0) u).val) = T₀ (k.coord u) := by
    have eq := hprod (0,k.coord u)
    rw [k.coord_spec] at eq
    exact eq
  have ha : Rotation (c₁ := c₁) k (characterI T₀) := by
    intro u
    apply T₀.injective
    rw [characterI_apply,← e,← e,hi' u]
  have hd₂ : DifferentiableAt ℝ (characterI T₀) 0 := differentiableAt_const _

  have hs₀ (b) : signedDifferential (c₁ 0) (k.lift b) = 0 := by
    obtain ⟨w,ζ,hw,hζ⟩ := hξ b
    exact signed_stationary_of_correction (c₁ 0) hw hζ
  have hi₁ (p : M₁) : k.base (teichI _ p) = I • k.base p := by
    rw [hb₁,hb₁]
    exact t.k.map_smul I p
  exact orthogonal_of_rate N₀ (harmonicPoint F c₁) k τ hk hE
    (fun p => (hb p).trans (hb₁ p).symm) hi₁ hpot (hf k T ht₀ hd he hm hpot)
    ha hd₂ hs₀ ht'

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
