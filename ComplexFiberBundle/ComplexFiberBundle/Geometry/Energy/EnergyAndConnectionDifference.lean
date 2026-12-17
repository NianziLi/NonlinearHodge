import ComplexFiberBundle.Geometry.Energy.CoarseHorizontal

/-! Li–Sheng, Proposition 6.29. The two complexified lifts use the
same real tangent coordinates. The energy connection is characterized
independently by the exterior derivative of the energy one-form. -/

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

private theorem split_sub {E : Type*} [AddCommGroup E] [Module ℂ E] (x y u v : E) :
    (2:ℂ)⁻¹ • (realVector x - I • realVector y) -
      (2:ℂ)⁻¹ • (realVector (x-u) - I • realVector (y-v)) =
      (2:ℂ)⁻¹ • (realVector u - I • realVector v) := by
  have sub (a b : E) : realVector (a-b) = realVector a - realVector b := rfl
  rw [← smul_sub,sub,sub,smul_sub I (realVector y)]
  congr 1
  abel

private theorem split_pair {E : Type*} [AddCommGroup E] [Module ℂ E] (x y : E) :
    (2:ℂ)⁻¹ • (realVector ((x-y)+(x-y)) -
      I • realVector ((I • x + I • y) + (I • x + I • y))) =
      (2:ℂ) • ((x,(0 : Conj E)) - (0,toConj y)) := by
  have sub (a b : E) : realVector (a-b) = realVector a - realVector b := rfl
  have add (a b : E) : realVector (a+b) = realVector a + realVector b := rfl
  rw [add,sub,add,add,← vector10 x,← vector01 y,two_smul,← smul_sub,← smul_add]
  rw [smul_add I,smul_add I]
  congr 1
  abel

namespace ProductCoordinates
variable (k : ProductCoordinates c M W)

theorem complex_difference (hp : k.Potential E i a)
    (H : ∀ ξ, HasHarmonicTheta P ξ) (b : BaseTangent j) :
    holomorphicPart k.lift b - holomorphicPart (k.corrected H) b =
    (2:ℂ) • insertVertical (k.inclusion hp) (theta10 P H b - complexC P (theta10 P H b)) := by
  let e := k.inclusion hp
  let u := thetaOperator P H b
  let x := inc e u
  let y := inc e (C P u)
  have he : inc e (shift P H b) = (x-y)+(x-y) := by
    rw [shift_apply,two_smul,map_add (inc e),map_sub (inc e)]
  have hi : inc e (shift P H (I • b)) = (I • x + I • y) + (I • x + I • y) := by
    rw [shift_apply,two_smul,map_add (inc e),map_smul (thetaOperator P H),← B_apply,
      CB,sub_neg_eq_add, ← BC P (thetaOperator P H b),B_apply,B_apply,map_add (inc e),
      map_smul (inc e),map_smul (inc e)]
  have hC : insertVertical e (theta10 P H b - complexC P (theta10 P H b)) =
      (x,0) - (0,toConj y) := by
    change (inc e (u - C P 0),toConj (inc e (0 - C P u))) =
      (x,0) - (0,toConj y)
    rw [map_zero,sub_zero,zero_sub,map_neg (inc e)]
    exact Prod.ext (sub_zero _).symm (zero_sub _).symm
  have hs (r : BaseTangent j) : k.corrected H r = k.lift r - inc e (shift P H r) := rfl
  rw [holomorphicPart,holomorphicPart,hs,hs,he,hi,hC]
  exact (split_sub _ _ _ _).trans (split_pair x y)

end ProductCoordinates
end Product
open Product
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


/-- Proposition 6.29, at the origin of arbitrary marked coordinates.
The lift for the product is constructed from the constant character
component. There is a unique lift for the actual energy Levi form,
and their almost connections have the specified difference. -/
theorem energyAndConnectionDifference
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
    (hd : DifferentiableAt ℝ a 0) :
    (∃! q, k.Symplectic (productEnergy N₀ K₁) i a q) ∧
    ∀ q, k.Symplectic (productEnergy N₀ K₁) i a q →
      ∀ b : BaseTangent j,
      holomorphicPart k.lift b - holomorphicPart q b =
        (2:ℂ) • insertVertical (k.inclusion hp)
          (theta10 (Pw 0) (k.has_theta B₀ R hm) b -
            complexC (Pw 0) (theta10 (Pw 0) (k.has_theta B₀ R hm) b)) := by
  let H := k.has_theta B₀ R hm
  have criterion := symplectic_iff N₀ K₁ k hk hE hb hi hp hf ha hd H
  refine ⟨⟨k.corrected H,(criterion _).mpr rfl,fun q hq => (criterion q).mp hq⟩,?_⟩
  intro q hq b
  rw [(criterion q).mp hq]
  exact k.complex_difference hp H b

end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
