import ComplexFiberBundle.Geometry.HodgeVariation.FixedEnergyDensity
import ComplexFiberBundle.Geometry.HodgeVariation.RealNormCoordinates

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

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

theorem moving_density_transport (F : Family M j) (m : M)
    (h : admissible (F.m m) 1)
    (hσ : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k ((j.e i).symm w)) z)
    {a b : ι → ℂ → L} (hr : MovingRead P' (F.m m) a b)
    (i : ι) (l : κ) (z : ℂ) (hz : z ∈ (j.e i).target)
    (hl : (j.e i).symm z ∈ (j'.e l).source) :
    let ζ := fun w => j'.e l ((j.e i).symm w)
    2 * det ((beltrami F m).v i z) * (kill (a i z) (b i z)).re =
      |(fderiv ℝ ζ z).det| * Dirichlet.density P' (central P') (zeroBase j') 0 l (ζ z) := by
  intro ζ
  obtain ⟨k,hk,r,hb,ha,T,hT,he,hf⟩ := hr i z hz
  let y := j'.e k ((j.e i).symm z)
  let φ := fun w => j'.e k ((j.e i).symm w)
  let μ := higgsFactor * (F.m m).v i z
  have hu : (beltrami F m).v i z = μ := by simp [beltrami,scaleBeltrami,μ]
  have hs : ‖μ‖ < 1 := by rw [← hu]; exact beltrami_small F h i z hz
  have hj : |(fderiv ℝ φ z).det| = det μ * normSq (r z) :=
    scalar_bar_det (f:=φ) hb.self_of_nhds ha.self_of_nhds hs
  have hv : kill (a i z) (b i z) = (normSq (r z) : ℂ) *
      kill (P'.H.a k y) (P'.dag k y (P'.H.a k y)) := by
    rw [he,hf]
    change killingForm ℂ L (T (r z • P'.H.a k y)) (T (P'.dag k y (r z • P'.H.a k y))) = _
    rw [killing_transport _ hT,map_smulₛₗ (P'.dag k y),killing_smul,map_smul,smul_eq_mul,←mul_assoc,mul_conj]
  refine Eq.trans ?_ (target_density_independent P' hz hk hl
    ((hσ i k z hz hk).differentiableAt (by simp)))
  change _ = |(fderiv ℝ φ z).det| * _
  rw [hj,fixed_energy_density P' k _ ((j'.e k).map_source hk),hv,hu,mul_re,
    ofReal_re,ofReal_im,zero_mul,sub_zero]
  change _ = _ * (2 * (kill (P'.H.a k y) (P'.dag k y (P'.H.a k y))).re)
  ring

theorem moving_density_continuous (F : Family M j) (m : M)
    (h : admissible (F.m m) 1)
    (hσ : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k ((j.e i).symm w)) z)
    {a b : ι → ℂ → L} (hr : MovingRead P' (F.m m) a b) :
    ∀ i z, z ∈ (j.e i).target → ContinuousAt
      (fun w => 2 * det ((beltrami F m).v i w) * (kill (a i w) (b i w)).re) z := by
  have h' := moving_density_transport F m h hσ hr
  have hcont := density_cont P' (central P') (admissible_zero (zeroBase j'))
  intro i z hz
  obtain ⟨k,hk⟩ := j'.cover ((j.e i).symm z)
  let φ := fun w => j'.e k ((j.e i).symm w)
  have hd : ContDiffAt ℝ ∞ φ z := hσ i k z hz hk
  have hf : ContinuousAt (fderiv ℝ φ) z := (hd.fderiv_right (m:=0) (by simp)).continuousAt
  have hc : ContinuousAt (fun w => |(fderiv ℝ φ w).det|) z :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp hf).abs
  apply (hc.mul ((hcont k (φ z) ((j'.e k).map_source hk)).comp hd.continuousAt)).congr_of_eventuallyEq
  filter_upwards [(j.e i).open_target.eventually_mem hz,
    ((j.e i).continuousAt_symm hz).eventually ((j'.e k).open_source.eventually_mem hk)] with w hw hw'
  exact h' i k w hw hw'

/-- Real change of area from the moving Beltrami coframe to any
holomorphic frame of the marked solution. -/
theorem movingRead_norm (F : Family M j) (m : M)
    (N : Partition j) (N' : Partition j')
    (h : admissible (F.m m) 1)
    (hσ : ∀ i k z, z ∈ (j.e i).target → (j.e i).symm z ∈ (j'.e k).source →
      ContDiffAt ℝ ∞ (fun w => j'.e k ((j.e i).symm w)) z)
    {a b : ι → ℂ → L} (hr : MovingRead P' (F.m m) a b) :
    N.integral (fun i z => 2 * det ((beltrami F m).v i z) * (kill (a i z) (b i z)).re) =
      fixedNorm N' P' := by
  have h' := moving_density_transport F m h hσ hr
  have hcont := density_cont P' (central P') (admissible_zero (zeroBase j'))
  exact partition_integral_transfer_real N N' (Homeomorph.refl X) _ _
    (moving_density_continuous F m h hσ hr) hcont hσ h'

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
