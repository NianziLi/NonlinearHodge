import ComplexFiberBundle.Geometry.Energy.PartialEnergy
import ComplexFiberBundle.Geometry.HodgeVariation.HamiltonianHiggsVectorField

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

set_option maxHeartbeats 2400000
/-- Coordinate changes on the fixed vertical fiber. The tensors appearing
in the two coordinate systems are compared separately on *all* inputs.
There is no choice of differentiable solution representatives on the
coarse locus. -/
structure ChartComparison (pr : OrbitDefect.Principal A₀ D₀ H₀)
    (hc : OrbitDefect.ComplexSemisimple H₀ e₀)
    (χ : GeometricChart (OrbitDefect.Marked.fixed F₀ A₀ j.e H₀ e₀)) where
  b : W → χ.D.Pts
  db : DifferentiableAt ℝ (fun w => (b w).val) 0
  orbit : HasOrbitChart (j := j) (χ.c (b 0))
  square : ∀ᶠ w in 𝓝 (0:W),
    higgsSquare (Pw w) = fiberQuadratic (j := j) pr hc (χ.c (b w))
  T : ChartTangents (j := j) pr hc χ
  Θ : RealTangent j → χ.D.Pts → Coord χ.D.dim
  Ω : χ.D.Pts → Coord χ.D.dim →L[ℂ] Coord χ.D.dim →L[ℂ] ℂ
  cΘ : ∀ ξ, Continuous (Θ ξ)
  cΩ : Continuous Ω
  defΘ : ∀ ξ, ChartTheta pr hc ξ χ T (Θ ξ)
  defΩ : ChartOmega pr hc χ T Ω
  theta_change : ∀ (ξ : RealTangent j) (v : V (Pw 0)),
    toClass (Pw 0) v = thetaClass (centralPair (Qw 0) (Pw 0)) ξ →
    Θ ξ (b 0) = fderiv ℝ (fun w => (b w).val) 0 (k.coord v)
  form_change : ∀ u v : V (Pw 0),
    Ω (b 0) (fderiv ℝ (fun w => (b w).val) 0 (k.coord u))
      (fderiv ℝ (fun w => (b w).val) 0 (k.coord v)) =
    omegaB (centralPair (Qw 0) (Pw 0)) (toClass (Pw 0) u) (toClass (Pw 0) v)

theorem chart_rate (J : ChartComparison (c₁ := c₁) k pr hc χ)
    (ξ : RealTangent j) (hξ : HasHarmonicTheta (Pw 0) ξ) (v : V (Pw 0)) :
    HasDerivAt (fun t : ℝ => hamiltonian Pw ξ (t • k.coord v))
      (omegaB (centralPair (Qw 0) (Pw 0)) (thetaClass (centralPair (Qw 0) (Pw 0)) ξ)
        (toClass (Pw 0) v)) 0 := by
  let b := J.b
  let D := fderiv ℝ (fun w => (b w).val) 0
  let omega₀ := (J.Ω (b 0) (J.Θ ξ (b 0))).restrictScalars ℝ
  have ht : HasFDerivAt (hamiltonian Pw ξ) (omega₀.comp D) 0 := by
    apply (chart_hamiltonian_pullback pr hc ξ χ J.T (J.Θ ξ) J.Ω
      (J.defΘ ξ) J.defΩ (J.cΘ ξ) J.cΩ (fun w => χ.c (b w)) 0 b J.db
      (Eventually.of_forall (fun _ => rfl)) J.orbit).congr_of_eventuallyEq
    filter_upwards [J.square] with w hw
    exact congrArg (quarterIntegral ξ) hw
  have hw : HasDerivAt (fun t : ℝ => t • k.coord v) (k.coord v) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (k.coord v)
  have ht' : HasFDerivAt (hamiltonian Pw ξ) (omega₀.comp D) ((0:ℝ) • k.coord v) := by
    rwa [zero_smul]
  apply (ht'.comp_hasDerivAt 0 hw).congr_deriv
  change J.Ω (J.b 0) (J.Θ ξ (J.b 0))
    (fderiv ℝ (fun w => (J.b w).val) 0 (k.coord v)) = _
  rw [J.theta_change ξ (theta (Pw 0) ξ hξ) (theta_spec ξ hξ), J.form_change,
    theta_spec ξ hξ]

/-- Rotation on the second coordinate is the A-rotation of the harmonic
representative, as in lines 2686 and 2690. -/
def Rotation (a : W → W →L[ℝ] W) : Prop :=
  ∀ v, a 0 (k.coord v) = k.coord (A (Pw 0) v)

theorem rotation_harmonic (hp : k.Potential E i a) (ha : Rotation (c₁ := c₁) k a) (w : W) :
    k.harmonic hp (a 0 w) = A (Pw 0) (k.harmonic hp w) := by
  have h := ha (k.harmonic hp w)
  rw [k.coord_harmonic] at h
  rw [h,k.harmonic_coord]

theorem mixed (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hf : ChartComparison (c₁ := c₁) k pr hc χ) (H₁ : ∀ ξ, HasHarmonicTheta (Pw 0) ξ) (ha : Rotation (c₁ := c₁) k a) (hd : DifferentiableAt ℝ a 0)
    (m : M) (v : V (Pw 0)) :
    energyLeviTwoForm (productEnergy N₀ K₁) i a (0,0) (m,0) (0,k.coord (A (Pw 0) v)) =
      mixedLevi (Pw 0) (k.base m) (A (Pw 0) v) := by
  let ξ := (baseEquiv j).symm (k.base m)
  let H := centralPair (Qw 0) (Pw 0)
  let d := fun u => omegaB H (thetaClass H ξ) (toClass (Pw 0) u)
  have hs (u : V (Pw 0)) :
      HasDerivAt (fun t : ℝ => hamiltonian Pw ξ (t • k.coord u)) (d u) 0 := by
    exact chart_rate k hf ξ (H₁ ξ) u
  obtain ⟨hr,hi'⟩ := base_rates N₀ K₁ k hk hE hb hi m
  have hre : fderiv ℝ (energyRate (productEnergy N₀ K₁) 0 m) 0 (k.coord v) =
      4 * (d v).re :=
    derivative_of_rate hE m _ hr
      ((reCLM.hasFDerivAt.comp_hasDerivAt 0 (hs v)).const_mul (4:ℝ))
  have him : fderiv ℝ (energyRate (productEnergy N₀ K₁) 0 (i m)) 0 (k.coord (A (Pw 0) v)) =
      -4 * (d (A (Pw 0) v)).im :=
    derivative_of_rate hE (i m) _ hi'
      ((imCLM.hasFDerivAt.comp_hasDerivAt 0 (hs (A (Pw 0) v))).const_mul (-4:ℝ))
  have sq (x : W) : a 0 (a 0 x) = -x := by
    obtain ⟨y,rfl⟩ := k.coord_onto x
    rw [ha,ha,A_sq,map_neg]
  rw [← ha v,energyLeviTwoForm_apply (productEnergy N₀ K₁) i a _ _ _ _ hE hd,
    productLeviForm_mixed (productEnergy N₀ K₁) i.toLinearMap a 0 m 0 (a 0 (k.coord v)) hE hd]
  refine (mixedLeviForm_eq_energyRates (productEnergy N₀ K₁) i.toLinearMap (a 0).toLinearMap 0 m 0 (k.coord v) hE sq).trans ?_
  change (fderiv ℝ (energyRate (productEnergy N₀ K₁) 0 m) 0 (k.coord v) +
    fderiv ℝ (energyRate (productEnergy N₀ K₁) 0 (i m)) 0 (a 0 (k.coord v))) / 2 = _
  rw [hre,ha,him]
  unfold mixedLevi
  dsimp only
  rw [A_sq]
  change (4 * (d v).re + -4 * (d (A (Pw 0) v)).im) / 2 =
    -(2 * d (A (Pw 0) v)).im - (2 * d (-v)).re
  have hneg : d (-v) = -d v := by
    exact (congrArg (omegaB H (thetaClass H ξ)) (map_neg (toClass (Pw 0)) v)).trans
      (map_neg (omegaB H (thetaClass H ξ)) (toClass (Pw 0) v))
  simp only [hneg,mul_re,mul_im,Complex.re_ofNat,Complex.im_ofNat,neg_re,neg_im]
  ring

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
