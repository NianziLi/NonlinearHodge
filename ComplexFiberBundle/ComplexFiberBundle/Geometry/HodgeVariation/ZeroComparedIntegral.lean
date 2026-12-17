import ComplexFiberBundle.Geometry.HodgeVariation.FixedEnergyDensity

noncomputable section
open Complex LieAlgebra Filter Set
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open BeltramiEnergy Dirichlet Dirichlet.Reduction Dirichlet.Reduction.Harmonic
open Dirichlet.Parametric ProductVariation HiggsJets

variable {X ι κ L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι} {j' : CurveAtlas X κ}
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {J' : AdjointFrames j' L}
  {P : HiggsData J} {P' : HiggsData J'} {D : PrincipalJet J} {D' : PrincipalJet J'}

private theorem conjugate_scalar_bar {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    ScalarBar (fun w => conj (f w)) z (conj (_root_.deriv f z)) := by
  refine ⟨_,Complex.conjCLE.hasFDerivAt.comp z
    (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ),?_⟩
  change conj (I * _root_.deriv f z) = I * (conj (1 * _root_.deriv f z) - _)
  rw [map_mul,conj_I,one_mul]
  ring

theorem zero_moving_read (P' : HiggsData J')
    (hh : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      DifferentiableAt ℂ (fun w => j'.e k ((j.e i).symm w)) z) :
    ∃ a b : ι → ℂ → L, MovingRead P' (zeroBase j) a b := by
  choose k hk using fun i z => j'.cover ((j.e i).symm z)
  let ζ := fun i z w => j'.e (k i z) ((j.e i).symm w)
  let a := fun i z => (_root_.deriv (ζ i z) z) • P'.H.a (k i z) (ζ i z z)
  let b := fun i z => P'.dag (k i z) (ζ i z z) (a i z)
  refine ⟨a,b,?_⟩
  intro i z hz
  have he : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (ζ i z) w := by
    filter_upwards [(j.e i).open_target.eventually_mem hz,
      ((j.e i).continuousAt_symm hz).eventually
        ((j'.e (k i z)).open_source.eventually_mem (hk i z))] with w hw hw'
    exact hh i _ w hw hw'
  refine ⟨k i z,hk i z,_root_.deriv (ζ i z),?_,he.mono (fun _ h => conjugate_scalar_bar h),
    LinearEquiv.refl ℂ L,(fun _ _ => rfl),rfl,rfl⟩
  filter_upwards [he] with w hw
  simpa only [zeroBase,mul_zero,zero_mul] using ScalarBar.ofHol hw

def constantSurface (j : CurveAtlas X ι) : Family ℝ j where
  m _ := zeroBase j
  center _ _ _ := rfl
  smooth _ _ _ := contDiffAt_const

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]
    {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
    {n : ℕ} {g₀ : GroupFrame G L n} {Q : Principal g₀ j Y}
    {P₀ : HiggsData Q.adjoint} {D₀ : PrincipalJet Q.adjoint}

theorem zero_compared_integral (C : HitchinConnection P₀ D₀)
    (C' : HitchinConnection P' D') (N : Partition j)
    (hσ : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k ((j.e i).symm w)) z)
    (h : ComparedFrames C C') {a b : ι → ℂ → L} (hr : MovingRead P' (zeroBase j) a b) :
    fixedNorm N P₀ = N.integral (fun i z =>
      2 * det ((beltrami (constantSurface j) 0).v i z) * (kill (a i z) (b i z)).re) := by
  let F := constantSurface j
  have he := solution_of_compared_frames (Qw:=fun _ : ℝ => Q) (Pw:=fun _ => P₀)
    (Dw:=fun _ => D₀) C' F (fun _ => C) (0,0) a b (center_small F) hσ hr h
  obtain ⟨hp,eq⟩ := he.energy N
  refine Eq.trans ?_ eq
  change fixedNorm N P₀ = higgsNorm F C N _
  have ht : (harmonicPoint F (Qw:=fun _ : ℝ => Q) (Pw:=fun _ => P₀)
      (Dw:=fun _ => D₀) (fun _ => C) 0 0).x = (basePoint F C).x := hp
  rw [norm_independent F C N N ht,norm_physical]
  change fixedNorm N P₀ = value C N (F.m 0) 1 (origin P₀)
  rw [origin_value,← central_energy]
  apply N.congr_density
  intro i z hz
  simp [Dirichlet.density,F,constantSurface,zeroBase]

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
