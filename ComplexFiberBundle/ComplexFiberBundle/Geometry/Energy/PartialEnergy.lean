import ComplexFiberBundle.Geometry.Energy.JointProduct
import ComplexFiberBundle.Geometry.Energy.EnergyProduct
import ComplexFiberBundle.Geometry.Energy.HamiltonianProduct

/-! On the marked product, compute the derivative in the first factor
from the fixed-monodromy norm, then differentiate that function in the
second factor. Neither derivative is part of the data. -/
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
set_option maxHeartbeats 2400000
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

open ProductVariation

variable {Qw : W → Principal g₀ j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}
    {c₁ : ∀ w, HitchinConnection (Pw w) (Dw w)}
    {F : Family M j} (N₀ : Partition j)
    (K₁ : ∀ w, M → Parametric.Point F (c₁ w))

/-- The actual squared norm of the Higgs field at each point. The flat
connection defining the harmonic equation at (m,w) is that at (0,w).
Only the pointwise reductions are used. -/
def productEnergy (y : M × W) : ℝ :=
  higgsNorm F (c₁ y.2) N₀ (K₁ y.2 y.1)

def coversBase : Prop :=
  ∀ᶠ w in 𝓝 (0:W), ∀ᶠ m in 𝓝 (0:M), (K₁ w m).x = m

def hamiltonian (Pw : ∀ w, HiggsData (Qw w).adjoint) (ξ : RealTangent j) (w : W) :=
  quarterIntegral ξ (higgsSquare (Pw w))

omit [FiniteDimensional ℝ W] in
theorem base_rate (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0)) (m : M) :
    energyRate (productEnergy N₀ K₁) 0 m =ᶠ[𝓝 (0:W)]
      fun w => 4 * (hamiltonian Pw (classOf (direction F m)) w).re := by
  have diff : ∀ᶠ w in 𝓝 (0:W), DifferentiableAt ℝ (productEnergy N₀ K₁) (0,w) := by
    have ht : Tendsto (fun w : W => ((0:M),w)) (𝓝 0) (𝓝 (0,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (ht.eventually (hE.eventually (by simp))).mono fun _ h => h.differentiableAt (by norm_num)
  filter_upwards [hk,diff] with w hw hd
  have H := (physical_rate F (c₁ w) N₀ N₀ (K₁ w) hw).1
  have inc := (hasFDerivAt_id (𝕜 := ℝ) (0:M)).prodMk (hasFDerivAt_const (𝕜 := ℝ) w (0:M))
  have he := hd.hasFDerivAt.comp (0:M) inc
  have eq := DFunLike.congr_fun (he.unique H) m
  rw [envelope_rate,← class_hamiltonian] at eq
  exact eq

variable (k : ProductCoordinates (c₁ 0) M W)

omit [FiniteDimensional ℝ W] in
theorem base_rates (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m) (m : M) :
    let ξ := (baseEquiv j).symm (k.base m)
    energyRate (productEnergy N₀ K₁) 0 m =ᶠ[𝓝 (0:W)]
      (fun w => 4 * (hamiltonian Pw ξ w).re) ∧
    energyRate (productEnergy N₀ K₁) 0 (i m) =ᶠ[𝓝 (0:W)]
      (fun w => -4 * (hamiltonian Pw ξ w).im) := by
  have hh : ∀ u, classOf (direction F u) = (baseEquiv j).symm (k.base u) :=
    fun u => (baseEquiv j).eq_symm_apply.mpr (hb u)
  constructor
  · simpa only [hh] using base_rate N₀ K₁ hk hE m
  · filter_upwards [base_rate N₀ K₁ hk hE (i m)] with w hw
    have e : classOf (direction F (i m)) = rotateBase ((baseEquiv j).symm (k.base m)) := by
      rw [hh,hi,rotateBase,Equiv.apply_symm_apply]
    rw [hw, e]
    have hz : ∀ ξ, hamiltonian Pw (rotateBase ξ) w = I * hamiltonian Pw ξ w := by
      intro ξ
      change (1/4:ℂ) * functional (rotateBase ξ) (higgsSquare (Pw w)) =
         I * ((1/4:ℂ) * functional ξ (higgsSquare (Pw w)))
      rw [functional_rotate]
      ring
    rw [hz]
    simp

omit [FiniteDimensional ℝ W] in
/-- A directional derivative of the horizontal slope identifies an
entry of the Hessian, since the energy itself is C². -/
theorem derivative_of_rate (hE : ContDiffAt ℝ 2 E (0,0))
    (m : M) (w : W) {f : W → ℝ} {d : ℝ}
    (hf : energyRate E 0 m =ᶠ[𝓝 (0:W)] f)
    (hd : HasDerivAt (fun t : ℝ => f (t • w)) d 0) :
    fderiv ℝ (energyRate E 0 m) 0 w = d := by
  have h := ((hE.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have incl := (hasFDerivAt_const (𝕜 := ℝ) (0:M) (0:W)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0:W))
  have ht : HasFDerivAt (energyRate E 0 m) _ 0 :=
    (h.comp 0 incl).clm_apply (hasFDerivAt_const (𝕜 := ℝ) (m,(0:W)) (0:W))
  have hw : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const w
  have hc : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hw.continuousAt.tendsto
  have df := ht.differentiableAt.hasFDerivAt
  have ds : HasFDerivAt (energyRate E 0 m) (fderiv ℝ (energyRate E 0 m) 0) ((0:ℝ) • w) := by
    rwa [zero_smul]
  have hf' : HasDerivAt (fun t : ℝ => energyRate E 0 m (t • w)) d 0 := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [hc.eventually hf] with x hx
    exact hx
  have hd' : HasDerivAt (energyRate E 0 m ∘ (fun t : ℝ => t • w))
      (fderiv ℝ (energyRate E 0 m) 0 w) 0 :=
    ds.comp_hasDerivAt 0 hw
  exact hd'.unique hf'

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
