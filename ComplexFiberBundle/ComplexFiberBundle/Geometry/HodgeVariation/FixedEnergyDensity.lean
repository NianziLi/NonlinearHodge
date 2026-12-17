import ComplexFiberBundle.Geometry.HodgeVariation.SignedFrameSolution
import ComplexFiberBundle.Geometry.HodgeVariation.FixedNormCoordinates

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

/-- On the fixed curve the real form in the Dirichlet integral
is (Φ − Φ*) / (2i). -/
theorem fixed_real_form (P : HiggsData J) (i : ι) (z v : ℂ) :
    realForm P (central P) i z v =
      higgsFactor • (v • P.H.a i z - P.dag i z (v • P.H.a i z)) := by
  change splitCoeff (higgsFactor • P.H.a i z)
    (P.dag i z (higgsFactor • P.H.a i z)) v = _
  simp only [splitCoeff,map_smulₛₗ,starFactor,smul_add,neg_smul,smul_neg,
    sub_eq_add_neg,smul_comm higgsFactor]

/-- The prescribed factor −2 in the wedge integral gives precisely
the factor 2 in the squared Higgs coefficient. -/
theorem fixed_energy_density (P : HiggsData J) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    Dirichlet.density P (central P) (zeroBase j) 0 i z =
      2 * normCross P (BeltramiEnergy.center P) (BeltramiEnergy.center P) i z := by
  have hh : small (zeroBase j) := fun _ _ _ => by simp [zeroBase]
  have h := density_is_wedge P (BeltramiEnergy.center P) _ hh i z hz
  have e (v : ℂ) : realField P (BeltramiEnergy.center P) (zeroBase j) i z v =
      realForm P (central P) i z v := by
    rw [fixed_real_form]
    simp [realField,higgs,coframe_apply,zeroBase,BeltramiEnergy.center]
  rw [funext e] at h
  simpa [Dirichlet.density,chartDensity,det,zeroBase] using h.symm

/-- When the reference curve is kept fixed, the Jacobian-weighted
density is independent of the holomorphic chart on the moving curve. -/
theorem target_density_independent (P' : HiggsData J') {i : ι} {k l : κ} {z : ℂ}
    (hz : z ∈ (j.e i).target)
    (hk : (j.e i).symm z ∈ (j'.e k).source)
    (hl : (j.e i).symm z ∈ (j'.e l).source)
    (hd : DifferentiableAt ℝ (fun w => j'.e k ((j.e i).symm w)) z) :
    let ζ := fun k w => j'.e k ((j.e i).symm w)
    let d := Dirichlet.density P' (central P') (zeroBase j') 0
    |(fderiv ℝ (ζ k) z).det| * d k (ζ k z) =
      |(fderiv ℝ (ζ l) z).det| * d l (ζ l z) := by
  intro ζ d
  let x := (j.e i).symm z
  let u := fun w => j'.e l ((j'.e k).symm w)
  have hu : DifferentiableAt ℂ u (ζ k z) := j'.compatible k l x hk hl
  have he : ζ l =ᶠ[𝓝 z] u ∘ ζ k := by
    filter_upwards [((j.e i).continuousAt_symm hz).eventually
      ((j'.e k).open_source.eventually_mem hk)] with w hw
    simp only [ζ,u,Function.comp_apply,(j'.e k).left_inv hw]
  have det_comp (A B : ℂ →L[ℝ] ℂ) : (A.comp B).det = A.det * B.det :=
    LinearMap.det_comp A.toLinearMap B.toLinearMap
  have hj : |(fderiv ℝ (ζ l) z).det| =
      ‖j'.jac k l x‖ ^ 2 * |(fderiv ℝ (ζ k) z).det| := by
    rw [he.fderiv_eq,fderiv_comp z (hu.restrictScalars ℝ) hd,det_comp,abs_mul,
      hol_abs_det hu,←normSq_eq_norm_sq]
    rfl
  have hs : d k (ζ k z) = ‖j'.jac k l x‖ ^ 2 * d l (ζ l z) := by
    unfold d
    rw [fixed_energy_density _ k _ ((j'.e k).map_source hk),
      fixed_energy_density _ l _ ((j'.e l).map_source hl)]
    change 2 * normCross _ _ _ k (j'.e k x) = _
    rw [normCross_glue P' _ _ k l x hk hl,mul_left_comm]
  rw [hj,hs]
  ring

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
