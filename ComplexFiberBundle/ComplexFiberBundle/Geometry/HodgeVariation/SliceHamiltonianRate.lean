import ComplexFiberBundle.Geometry.HodgeVariation.SliceExponentialAxes
import ComplexFiberBundle.Geometry.HodgeVariation.SliceVelocityCancellation
import ComplexFiberBundle.Geometry.Energy.CoarseHorizontal
import ComplexFiberBundle.Geometry.Energy.HamiltonianProduct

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
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

variable {U F₀ : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀]

/-- Compute the fixed-curve Hamiltonian rate along the actual marked
product. The only comparisons with the transported representatives
are values of the complex structure and of the Higgs form. -/
theorem chart_rate_of_slice_all {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g)
    (hp : k.Potential E i a)
    {T : M × W → U} (ht : T (0,0) = 0) (hd : DifferentiableAt ℝ T (0,0))
    (θ : U ≃ₗ[ℂ] SemiharmonicTangent (c₁ 0))
    (hm : ∀ y, θ (fderiv ℝ T (0,0) y) = k.joint y)
    {σ : U → F₀} {r : F₀ → (ι → ℂ → ℂ) × (ι → ℂ → L) × (ι → ℂ → L)}
    (hσ : DifferentiableAt ℝ σ 0)
    (htan : ∀ x, ∃ u : jointCycles (Pw 0), u.val = r (fderiv ℝ σ 0 x) ∧
      (jointGauges (Pw 0)).mkQ u = sliceCoordinates (c₁ 0) (θ x))
    (R : SliceValues (Pw 0) σ r) (m : SliceMotion j U)
    (hrep : ∀ l z, z ∈ (j.e l).target → ∀ᶠ w in 𝓝 (0:W),
      R.intertwines m l (T (0,w)) z ∧ ∃ A : L ≃ₗ[ℂ] L,
        (∀ p q, A ⁅p,q⁆ = ⁅A p,A q⁆) ∧
        R.pulled m l (T (0,w)) z = A ((Pw w).H.a l z)) :
    ∀ ξ : RealTangent j, ∀ v : V (Pw 0),
      HasDerivAt (fun t : ℝ => hamiltonian Pw ξ (t • k.coord v))
        (omegaB (centralPair (Qw 0) (Pw 0)) (thetaClass (centralPair (Qw 0) (Pw 0)) ξ)
          (toClass (Pw 0) v)) 0 := by
  have hr : ReadsHiggs (Pw 0) (k.harmonic hp) (fun w => higgsSquare (Pw w)) := by
    intro l z hz
    refine ⟨fun w => R.pulled m l (T (0,w)) z,by simp only [ht,R.pulled_zero m l z hz],?_,?_⟩
    · filter_upwards [hrep l z hz] with w hw
      obtain ⟨A,hA,hA'⟩ := hw.2
      rw [hA']
      exact (killing_transport A hA _ _).symm
    intro w
    let γ := fun t : ℝ => T (0,t • w)
    let b := fderiv ℝ T (0,0) (0,w)
    have h₀ : γ 0 = 0 := by simp [γ,ht]
    have hw : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const w
    have hγ : HasDerivAt γ b 0 := by
      have hT : HasFDerivAt T (fderiv ℝ T (0,0)) (0,(0:ℝ) • w) := by
        rw [zero_smul]
        exact hd.hasFDerivAt
      exact hT.comp_hasDerivAt (0:ℝ) ((hasDerivAt_const 0 (0:M)).prodMk hw)
    obtain ⟨u,hu,hv⟩ := htan b
    have he : (jointGauges (Pw 0)).mkQ u = fiberMap (Pw 0) (toClass (Pw 0) (k.harmonic hp w)) := by
      rw [hv,show θ b = k.joint (0,w) from hm _,k.harmonic_class hp]
    have hw₀ : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using hw.continuousAt.tendsto
    obtain ⟨s,hs⟩ := R.vertical_velocity m hg h2 (c₁ 0) h₀ hγ hσ u hu (k.harmonic hp w) he
      (fun l' z' hz' => hw₀.eventually ((hrep l' z' hz').mono fun _ h => h.1))
    exact ⟨s l z,hs l z hz⟩
  intro ξ v
  have h := vertical_rate (Qw 0) (Pw 0) _ _ hr ξ (k.coord v)
  rw [k.harmonic_coord hp] at h
  exact h

/-- Specialization used by the mixed energy identity. -/
theorem chart_rate_of_slice {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g)
    (hp : k.Potential E i a)
    {T : M × W → U} (ht : T (0,0) = 0) (hd : DifferentiableAt ℝ T (0,0))
    (θ : U ≃ₗ[ℂ] SemiharmonicTangent (c₁ 0))
    (hm : ∀ y, θ (fderiv ℝ T (0,0) y) = k.joint y)
    {σ : U → F₀} {r : F₀ → (ι → ℂ → ℂ) × (ι → ℂ → L) × (ι → ℂ → L)}
    (hσ : DifferentiableAt ℝ σ 0)
    (htan : ∀ x, ∃ u : jointCycles (Pw 0), u.val = r (fderiv ℝ σ 0 x) ∧
      (jointGauges (Pw 0)).mkQ u = sliceCoordinates (c₁ 0) (θ x))
    (R : SliceValues (Pw 0) σ r) (m : SliceMotion j U)
    (hrep : ∀ l z, z ∈ (j.e l).target → ∀ᶠ w in 𝓝 (0:W),
      R.intertwines m l (T (0,w)) z ∧ ∃ A : L ≃ₗ[ℂ] L,
        (∀ p q, A ⁅p,q⁆ = ⁅A p,A q⁆) ∧
        R.pulled m l (T (0,w)) z = A ((Pw w).H.a l z)) :
    ∀ ξ : RealTangent j, HasHarmonicTheta (Pw 0) ξ → ∀ v : V (Pw 0),
      HasDerivAt (fun t : ℝ => hamiltonian Pw ξ (t • k.coord v))
        (omegaB (centralPair (Qw 0) (Pw 0)) (thetaClass (centralPair (Qw 0) (Pw 0)) ξ)
          (toClass (Pw 0) v)) 0 := by
  intro ξ _ v
  exact chart_rate_of_slice_all k hg h2 hp ht hd θ hm hσ htan R m hrep ξ v

end Product
end Connection
end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
