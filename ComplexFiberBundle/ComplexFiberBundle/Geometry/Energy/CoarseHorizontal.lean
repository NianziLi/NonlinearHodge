import ComplexFiberBundle.Geometry.Energy.CoarseMixed

/-! The symplectic connection is the unique orthogonal lift for the
actual energy Levi form on the product. Orthogonality is tested on all
vertical coordinate vectors. -/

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

namespace ProductCoordinates
variable (k : ProductCoordinates c M W)

/-- Definition of the symplectic horizontal lift using the energy on
the given product chart. No reference to Θ or the connection difference. -/
def Symplectic (E : M × W → ℝ) (i : M →L[ℝ] M) (a : W → W →L[ℝ] W)
    (q : BaseTangent j →ₗ[ℝ] SemiharmonicTangent c) : Prop :=
  ∀ b, tangentProjection c (q b) = b ∧
    ∀ w : W, energyLeviTwoForm E i a (0,0) (k.joint.symm (q b)) (0,w) = 0

def corrected (H : ∀ ξ, HasHarmonicTheta P ξ) : BaseTangent j →ₗ[ℝ] SemiharmonicTangent c :=
  k.lift - (((LinearMap.ker (tangentProjection c)).subtype.comp
    (verticalMap c)).restrictScalars ℝ).comp (shift P H)

theorem corrected_apply (H : ∀ ξ, HasHarmonicTheta P ξ) (b : BaseTangent j) :
    k.corrected H b = k.lift b - (verticalMap c (shift P H b)).val := rfl

theorem corrected_proj (H : ∀ ξ, HasHarmonicTheta P ξ) (b : BaseTangent j) :
    tangentProjection c (k.corrected H b) = b := by
  rw [corrected_apply,map_sub,k.lift_proj,show
    tangentProjection c (verticalMap c (shift P H b)).val = 0 from
      (verticalMap c (shift P H b)).property,sub_zero]

theorem joint_sub (b : BaseTangent j) (u : V P) :
    k.joint (k.base.symm b,-k.coord u) = k.lift b - (verticalMap c u).val := by
  rw [← k.coord_spec,show k.lift b = k.joint (k.base.symm b,0) from rfl,← map_sub]
  simp

theorem joint_read (x : SemiharmonicTangent c) (b : BaseTangent j)
    (hx : tangentProjection c x = b) :
    ∃ u : V P, k.joint.symm x = (k.base.symm b,-k.coord u) := by
  have h := k.forget (k.joint.symm x)
  rw [k.joint.apply_symm_apply,hx] at h
  obtain ⟨u,hu⟩ := k.coord_onto (-(k.joint.symm x).2)
  exact ⟨u,Prod.ext (k.base.eq_symm_apply.mpr h.symm) (by simp [hu])⟩

end ProductCoordinates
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

theorem pairing (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hp : k.Potential (productEnergy N₀ K₁) i a)
    (H : ∀ ξ, HasHarmonicTheta (Pw 0) ξ)
    (hf : ChartComparison (c₁ := c₁) k pr hc χ) (ha : Rotation (c₁ := c₁) k a)
    (hd : DifferentiableAt ℝ a 0)
    (m : M) (u v : V (Pw 0)) :
    energyLeviTwoForm (productEnergy N₀ K₁) i a (0,0) (m,k.coord u) (0,k.coord v) =
      againstVertical (Pw 0) (k.base m,u) v := by
  have hm := mixed N₀ K₁ k hk hE hb hi hf H ha hd m (-A (Pw 0) v)
  rw [map_neg,A_sq,neg_neg] at hm
  rw [show (m,k.coord u) = (m,0) + (0,k.coord u) by simp,
    map_add,add_apply,hm,hp u v]
  rfl

theorem symplectic_iff (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (hb : ∀ m, baseEquiv j (classOf (direction F m)) = k.base m)
    (hi : ∀ m, k.base (i m) = I • k.base m)
    (hp : k.Potential (productEnergy N₀ K₁) i a)
    (hf : ChartComparison (c₁ := c₁) k pr hc χ) (ha : Rotation (c₁ := c₁) k a)
    (hd : DifferentiableAt ℝ a 0)
    (H : ∀ ξ, HasHarmonicTheta (Pw 0) ξ)
    (q : BaseTangent j →ₗ[ℝ] SemiharmonicTangent (c₁ 0)) :
    k.Symplectic (productEnergy N₀ K₁) i a q ↔ q = k.corrected H := by
  have eq (b : BaseTangent j) (u v : V (Pw 0)) :
      energyLeviTwoForm (productEnergy N₀ K₁) i a (0,0)
        (k.base.symm b,-k.coord u) (0,k.coord v) =
      againstVertical (Pw 0) (b,-u) v := by
    simpa only [map_neg, LinearEquiv.apply_symm_apply] using
      pairing N₀ K₁ k hk hE hb hi hp H hf ha hd (k.base.symm b) (-u) v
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
