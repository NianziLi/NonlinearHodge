import ComplexFiberBundle.Geometry.HodgeVariation.QuotientComplexEnergy

/-! The restriction to a marked fiber of the energy on the joint moduli.
We use Hitchin (9.10), cited at line 2784, only on complex lines in a
fixed-surface holomorphic character chart. All identifications involving
the joint coordinates, as well as polarization, are proved here. -/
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

variable {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀]
    (T₀ : W ≃L[ℝ] W₀)
    {Y₀ : Type*} [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀]
    {y : Y₀} {θ : Y₀ ≃ₗ[ℂ] SemiharmonicTangent (c₁ 0)}
    {χ₀ : Y₀ → W₀}

omit [FiniteDimensional ℝ W] in
private theorem hessian_linear {e : W₀ → ℝ}
    (hE : ContDiffAt ℝ 2 E (0,0)) (L : W₀ →L[ℝ] M × W)
    (he : e =ᶠ[𝓝 0] E ∘ L) (v w : W₀) :
    fderiv ℝ (fderiv ℝ e) 0 v w =
      fderiv ℝ (fderiv ℝ E) (0,0) (L v) (L w) := by
  have h₀ : L 0 = (0,0) := map_zero L
  have h : ContDiffAt ℝ 2 E (L 0) := by rw [h₀]; exact hE
  have hd : DifferentiableAt ℝ (fderiv ℝ E) (L 0) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₁ : fderiv ℝ e =ᶠ[𝓝 0] fun z => (fderiv ℝ E (L z)).comp L := by
    filter_upwards [he.eventuallyEq_nhds,L.continuous.continuousAt.tendsto.eventually
      (h.eventually (by simp))] with z hz hz'
    rw [hz.fderiv_eq,fderiv_comp z (hz'.differentiableAt (by norm_num)) L.differentiableAt,
      L.hasFDerivAt.fderiv]
  have d := ((hd.hasFDerivAt.comp (0:W₀) L.hasFDerivAt).clm_comp
    (hasFDerivAt_const (𝕜 := ℝ) L (0:W₀))).fderiv
  rw [h₁.fderiv_eq]
  simp only [Function.comp_def] at d
  rw [d,h₀]
  simp

omit [FiniteDimensional ℝ W] in
private theorem vertical_levi (hE : ContDiffAt ℝ 2 E (0,0)) (i : M →L[ℝ] M)
    (v w : W) :
    energyLeviTwoForm E i (characterI T₀) (0,0) (0,v) (0,w) =
      (fderiv ℝ (fderiv ℝ E) (0,0) (0,w) (0,characterI T₀ 0 v) -
       fderiv ℝ (fderiv ℝ E) (0,0) (0,v) (0,characterI T₀ 0 w)) / 2 := by
  have hd : DifferentiableAt ℝ (characterI T₀) 0 := differentiableAt_const _
  have hz : fderiv ℝ (characterI T₀) 0 = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (characterI T₀ 0) (0:W)).fderiv
  rw [energyLeviTwoForm_apply E i _ 0 0 _ _ hE hd,productLeviForm,
    fderiv_dCE _ _ _ _ _ _ _ hE hd,fderiv_dCE _ _ _ _ _ _ _ hE hd,hz]
  simp only [map_zero, zero_apply, show ((0:M),(0:W)) = 0 from rfl,
    add_zero, neg_sub_neg]

/-- The squared norm on a single Riemann surface with its unchanged
complex structure, evaluated at the configuration itself. -/
def fixedNorm (N : Partition j) {J : AdjointFrames j L} (P : HiggsData J) :=
  Dirichlet.energy P N (zeroBase j) (central P) 0

omit [FiniteDimensional ℝ W] [InnerProductSpace ℝ W] in
theorem fixedNorm_eq (hk : coversBase K₁) :
    ∀ᶠ w in 𝓝 (0:W), fixedNorm N₀ (Pw w) = productEnergy N₀ K₁ (0,w) := by
  filter_upwards [hk] with w hw
  have hw' : (K₁ w 0).x = (basePoint F (c₁ w)).x := hw.self_of_nhds
  change fixedNorm N₀ (Pw w) = higgsNorm F (c₁ w) N₀ (K₁ w 0)
  rw [norm_independent F (c₁ w) N₀ N₀ hw', norm_physical]
  change fixedNorm N₀ (Pw w) = value (c₁ w) N₀ (F.m 0) 1 (origin (Pw w))
  rw [origin_value, ← central_energy]
  apply N₀.congr_density
  intro l z hz
  simp [Dirichlet.density,F.center l z hz]

/-- The fixed-surface input of line 2784 (Hitchin (9.10)) in its
diagonal form. For the line of tangent `z` in a holomorphic character
chart, the real Laplacian of the fixed energy is twice the squared
Hitchin length of its harmonic representative. The convention is
`ω = i ∂∂̄ E`. No family or base occurs in this statement. -/
def FixedHitchinPotential (P : HiggsData Q.adjoint)
    (ν : characterTangent (oppositeData P) ≃ₗ[ℂ] W₀) (e : W₀ → ℝ) : Prop :=
  ∀ v : V P,
    let z := ν (closedClass (signedRate P v) (signedRate_flat (Q := Q) (P := P) v))
    fderiv ℝ (fderiv ℝ e) 0 z z + fderiv ℝ (fderiv ℝ e) 0 (I • z) (I • z) =
      2 * g P v v

theorem coord_signed_rate
    (T : M × W → Y₀) (ht : T (0,0) = y) (hd : DifferentiableAt ℝ T (0,0))
    (he : χ₀ ∘ T =ᶠ[𝓝 (0,0)] T₀ ∘ Prod.snd)
    (hχ : DifferentiableAt ℝ χ₀ y)
    (hm : ∀ v, θ (fderiv ℝ T (0,0) v) = k.joint v)
    (ν : characterTangent (oppositeData (Pw 0)) ≃ₗ[ℂ] W₀)
    (hν : SliceRates (c₁ 0) θ χ₀ y ν) (v : V (Pw 0)) :
    T₀ (k.coord v) = ν (closedClass (signedRate (Pw 0) v) (signedRate_flat (Q := Qw 0) (P := Pw 0) v)) := by
  have h := product_coordinate_reading k T₀ T ht hd he hχ hm (0,k.coord v)
  rw [k.coord_spec] at h
  change fderiv ℝ χ₀ y (θ.symm (intoKernel (c₁ 0) v).val) = T₀ (k.coord v) at h
  obtain ⟨w,hw,hw'⟩ := signed_rate_velocity (c₁ 0) v
  rw [← hw,slice_rates_derivative (c₁ 0) θ χ₀ y ν hχ hν] at h
  refine h.symm.trans (congrArg ν (Subtype.ext ?_))
  exact congrArg (exactForms (oppositeData (Pw 0))).mkQ hw'.symm

omit [FiniteDimensional ℝ W] [ConnectedSpace X] in
private theorem polarize {J : AdjointFrames j L} {R : HiggsData J}
    {D' : PrincipalJet J} (C : HitchinConnection R D')
    (f : V R →ₗ[ℝ] M × W)
    (H : (M × W) →L[ℝ] (M × W) →L[ℝ] ℝ)
    (hs : ∀ x y, H x y = H y x)
    (hh : ∀ v : V R, H (f v) (f v) + H (f (A R v)) (f (A R v)) = 2 * g R v v)
    (v w : V R) :
    (H (f w) (f (A R v)) - H (f v) (f (A R w))) / 2 = g R (A R v) w := by
  have pair (u : V R) :
      H (f u) (f w) + H (f (A R u)) (f (A R w)) = 2 * g R u w := by
    have hp := hh (u+w)
    simp only [map_add, add_apply, LinearMap.add_apply] at hp
    rw [hs (f w) (f u), hs (f (A R w)) (f (A R u)), g_symm R C w u] at hp
    linarith only [hh u, hh w, hp]
  have h := pair (A R v)
  rw [A_sq,map_neg,map_neg,neg_apply,hs (f (A R v)) (f w)] at h
  linarith only [h]

/-- Restricting the joint Levi form to the true vertical directions gives
the Hitchin form. Only the diagonal fixed-fiber formula is used. -/
theorem marked_potential
    (hk : coversBase K₁)
    (hE : ContDiffAt ℝ 2 (productEnergy N₀ K₁) (0,0))
    (T : M × W → Y₀) (ht : T (0,0) = y) (hd : DifferentiableAt ℝ T (0,0))
    (he : χ₀ ∘ T =ᶠ[𝓝 (0,0)] T₀ ∘ Prod.snd)
    (hχ : DifferentiableAt ℝ χ₀ y)
    (hm : ∀ v, θ (fderiv ℝ T (0,0) v) = k.joint v)
    (ν : characterTangent (oppositeData (Pw 0)) ≃ₗ[ℂ] W₀)
    (hν : SliceRates (c₁ 0) θ χ₀ y ν)
    (hfixed : FixedHitchinPotential (Q := Qw 0) (Pw 0) ν (fun z => fixedNorm N₀ (Pw (T₀.symm z)))) :
    k.Potential (productEnergy N₀ K₁) i (characterI T₀) := by
  let R := Pw 0
  let B : W₀ →L[ℝ] M × W := (0 : W₀ →L[ℝ] M).prod T₀.symm.toContinuousLinearMap
  let f : V R →ₗ[ℝ] M × W := (0 : V R →ₗ[ℝ] M).prod k.coord
  let E := productEnergy N₀ K₁
  let e := fun z => fixedNorm N₀ (Pw (T₀.symm z))
  let H := fderiv ℝ (fderiv ℝ E) (0,0)
  have hT : Tendsto T₀.symm (𝓝 0) (𝓝 0) := by
    simpa using T₀.symm.continuous.tendsto 0
  have hres : e =ᶠ[𝓝 0] E ∘ B := hT.eventually (fixedNorm_eq N₀ K₁ hk)
  have hc (v : V R) : characterI T₀ 0 (k.coord v) = k.coord (A R v) := by
    apply T₀.injective
    rw [characterI_apply]
    have aux (u : V R) : T₀ (k.coord u) =
        fderiv ℝ χ₀ y (θ.symm (intoKernel (c₁ 0) u).val) := by
      have h := product_coordinate_reading k T₀ T ht hd he hχ hm (0,k.coord u)
      rw [k.coord_spec] at h
      exact h.symm
    rw [aux,aux]
    exact ((slice_rates (c₁ 0) θ χ₀ y ν hχ hν).2 v).symm
  have hB (v : V R) : B (T₀ (k.coord v)) = f v :=
    Prod.ext rfl (T₀.symm_apply_apply _)
  have hh (v : V R) : H (f v) (f v) + H (f (A R v)) (f (A R v)) = 2 * g R v v := by
    have hp : (let z := ν (closedClass (signedRate (Pw 0) v) (signedRate_flat (Q := Qw 0) (P := Pw 0) v))
               fderiv ℝ (fderiv ℝ e) 0 z z + fderiv ℝ (fderiv ℝ e) 0 (I • z) (I • z) =
                 2 * g R v v) := hfixed v
    dsimp only at hp
    rw [← coord_signed_rate k T₀ T ht hd he hχ hm ν hν v,
        ← characterI_apply, hc, hessian_linear hE B hres, hessian_linear hE B hres,
        hB, hB] at hp
    exact hp
  intro v w
  rw [vertical_levi T₀ hE, hc, hc]
  exact polarize (c₁ 0) f H (hE.isSymmSndFDerivAt (by norm_num)).eq hh v w


end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint
end
