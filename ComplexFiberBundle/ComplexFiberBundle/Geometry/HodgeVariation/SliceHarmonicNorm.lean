import ComplexFiberBundle.Geometry.HodgeVariation.ActualHarmonicNorm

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
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

open BeltramiEnergy Set Dirichlet Dirichlet.Reduction
open Dirichlet.Reduction.Harmonic Dirichlet.Parametric MetricJet

open HiggsJets HiggsJets.QuadraticInvariant HiggsJets.QuadraticIntegral
open ProductVariation


variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : U → ι → ℂ → L} {u : U}

/-- C² dependence of the Cartan involution is read on fixed vectors,
as in the local harmonic metric in CTW, proof of Theorem 4.23. -/
def RegularAdjoint (j : CurveAtlas X ι) (u : U)
    (τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L) : Prop :=
  ∀ v : L, RegularField j u (fun y i z => τ y i z v)

theorem RegularAdjoint.apply {τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (hτ : RegularAdjoint j u τ) (ha : RegularField j u a) :
    RegularField j u (fun y i z => τ y i z (a y i z)) := by
  intro i z hz l
  let B := Module.finBasis ℂ L
  have e (p : U × ℂ) : l (τ p.1 i p.2 (a p.1 i p.2)) =
      ∑ k, conj (B.coord k (a p.1 i p.2)) * l (τ p.1 i p.2 (B k)) := by
    conv_lhs => rw [← B.sum_repr (a p.1 i p.2)]
    simp only [map_sum,map_smulₛₗ,smul_eq_mul,RingHom.id_apply]
    rfl
  rw [funext e]
  refine ContDiffAt.sum fun k _ => ?_
  exact (Complex.conjCLE.contDiff.contDiffAt.comp _ (ha i z hz (B.coord k))).mul
    (hτ (B k) i z hz l)

omit [FiniteDimensional ℂ L] in
theorem RegularField.comp (h : RegularField j u a)
    {v : V} {T : V → U} (hT : T v = u) (dT : ContDiffAt ℝ 2 T v) :
    RegularField j v (a ∘ T) := by
  subst u
  intro i z hz l
  exact (h i z hz l).comp (f := fun p : V × ℂ => (T p.1,p.2)) (v,z)
    ((dT.comp (v,z) contDiffAt_fst).prodMk contDiffAt_snd)
variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
    {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {n : ℕ} {g₀ : GroupFrame G L n}
    {M W : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Qw : W → Principal g₀ j Y}
    {Pw : ∀ w, HiggsData (Qw w).adjoint}
    {Dw : ∀ w, PrincipalJet (Qw w).adjoint}


/-- The unchosen pointwise harmonic equation and the smooth slice
coefficients imply the two analytic hypotheses used in the product
formula. In particular the choice of point need not be differentiable. -/
theorem slice_harmonic_norm (N : Partition j)
    {F : Family M j} {c : ∀ w, HitchinConnection (Pw w) (Dw w)}
    {τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    {T : M × W → U} (hT : T (0,0) = u) (dT : ContDiffAt ℝ ∞ T (0,0))
    (ha : RegularField j u a) (hτ : RegularAdjoint j u τ)
    (hs : ∀ᶠ v in 𝓝 (0,0), ReadsSolution F c (a ∘ T)
      ((fun y i z => τ y i z (a y i z)) ∘ T) v) :
    coversBase (harmonicPoint F c) ∧
    ContDiffAt ℝ 2 (productEnergy N (harmonicPoint F c)) (0,0) := by
  have ht : ContDiffAt ℝ 2 T (0,0) := dT.of_le (by simp)
  exact actual_harmonic_norm N hs (ha.comp hT ht) ((hτ.apply ha).comp hT ht)

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
