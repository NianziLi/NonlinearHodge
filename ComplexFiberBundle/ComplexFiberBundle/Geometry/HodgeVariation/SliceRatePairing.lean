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
theorem mixed_of_chart_rate (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hf : ∀ ξ : RealTangent j, HasHarmonicTheta (Pw 0) ξ → ∀ v : V (Pw 0),
      HasDerivAt (fun t : ℝ => hamiltonian Pw ξ (t • k.coord v))
        (omegaB (centralPair (Qw 0) (Pw 0)) (thetaClass (centralPair (Qw 0) (Pw 0)) ξ)
          (toClass (Pw 0) v)) 0) (H₁ : ∀ ξ, HasHarmonicTheta (Pw 0) ξ) (ha : Rotation (c₁ := c₁) k a) (hd : DifferentiableAt ℝ a 0)
    (m : M) (v : V (Pw 0)) :
    energyLeviTwoForm (productEnergy N₀ K₁) i a (0,0) (m,0) (0,k.coord (A (Pw 0) v)) =
      mixedLevi (Pw 0) (k.base m) (A (Pw 0) v) := by
  let ξ := (baseEquiv j).symm (k.base m)
  let H := centralPair (Qw 0) (Pw 0)
  let d := fun u => omegaB H (thetaClass H ξ) (toClass (Pw 0) u)
  have hs (u : V (Pw 0)) :
      HasDerivAt (fun t : ℝ => hamiltonian Pw ξ (t • k.coord u)) (d u) 0 := by
    exact hf ξ (H₁ ξ) u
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

theorem pairing_of_chart_rate (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hp : k.Potential (productEnergy N₀ K₁) i a)
    (H : ∀ ξ, HasHarmonicTheta (Pw 0) ξ)
    (hf : ∀ ξ : RealTangent j, HasHarmonicTheta (Pw 0) ξ → ∀ v : V (Pw 0),
      HasDerivAt (fun t : ℝ => hamiltonian Pw ξ (t • k.coord v))
        (omegaB (centralPair (Qw 0) (Pw 0)) (thetaClass (centralPair (Qw 0) (Pw 0)) ξ)
          (toClass (Pw 0) v)) 0) (ha : Rotation (c₁ := c₁) k a)
    (hd : DifferentiableAt ℝ a 0)
    (m : M) (u v : V (Pw 0)) :
    energyLeviTwoForm (productEnergy N₀ K₁) i a (0,0) (m,k.coord u) (0,k.coord v) =
      againstVertical (Pw 0) (k.base m,u) v := by
  have hm := mixed_of_chart_rate N₀ K₁ k hk hE hb hi hf H ha hd m (-A (Pw 0) v)
  rw [map_neg,A_sq,neg_neg] at hm
  rw [show (m,k.coord u) = (m,0) + (0,k.coord u) by simp,
    map_add,add_apply,hm,hp u v]
  rfl

theorem symplectic_iff_of_chart_rate (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hp : k.Potential (productEnergy N₀ K₁) i a)
    (hf : ∀ ξ : RealTangent j, HasHarmonicTheta (Pw 0) ξ → ∀ v : V (Pw 0),
      HasDerivAt (fun t : ℝ => hamiltonian Pw ξ (t • k.coord v))
        (omegaB (centralPair (Qw 0) (Pw 0)) (thetaClass (centralPair (Qw 0) (Pw 0)) ξ)
          (toClass (Pw 0) v)) 0) (ha : Rotation (c₁ := c₁) k a)
    (hd : DifferentiableAt ℝ a 0)
    (H : ∀ ξ, HasHarmonicTheta (Pw 0) ξ)
    (q : BaseTangent j →ₗ[ℝ] SemiharmonicTangent (c₁ 0)) :
    k.Symplectic (productEnergy N₀ K₁) i a q ↔ q = k.corrected H := by
  have eq (b : BaseTangent j) (u v : V (Pw 0)) :
      energyLeviTwoForm (productEnergy N₀ K₁) i a (0,0)
        (k.base.symm b,-k.coord u) (0,k.coord v) =
      againstVertical (Pw 0) (b,-u) v := by
    simpa only [map_neg, LinearEquiv.apply_symm_apply] using
      pairing_of_chart_rate N₀ K₁ k hk hE hb hi hp H hf ha hd (k.base.symm b) (-u) v
  constructor
  · intro h
    apply LinearMap.ext
    intro b
    obtain ⟨hproj,ho⟩ := h b
    obtain ⟨u,hu⟩ := k.joint_read (q b) b hproj
    have hshift : u = shift (Pw 0) H b := by
      apply (lift_unique (c₁ 0) H b u).mp
      intro v
      rw [← eq b u v,← hu]
      exact ho (k.coord v)
    have hs := congrArg k.joint hu
    rw [k.joint.apply_symm_apply,k.joint_sub,hshift] at hs
    exact hs
  · rintro rfl b
    refine ⟨k.corrected_proj H b,?_⟩
    intro w
    obtain ⟨v,rfl⟩ := k.coord_onto w
    rw [k.corrected_apply,← k.joint_sub,k.joint.symm_apply_apply,eq]
    exact (lift_unique (c₁ 0) H b _).mpr rfl v

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
