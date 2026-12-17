import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCTWFields
import ComplexFiberBundle.Geometry.HodgeVariation.InfiniteHarmonicNorm
noncomputable section
open Complex Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open BeltramiEnergy Set Dirichlet Dirichlet.Parametric
open ProductVariation

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {J : AdjointFrames j L} {P : HiggsData J}
    {U M E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : U → E} {r : E → (ι → ℂ → ℂ) × (ι → ℂ → L) × (ι → ℂ → L)}

variable (R : SliceValues P σ r) (m : SliceMotion j U) (F : Family M j) (π : U → M)

private theorem backward_unit_smooth :
    ContDiffAt ℝ ∞ (fun b => backward b 1) 0 := by
  have he : (fun b => backward b 1) = fun b : ℂ => (1 - b * conj b)⁻¹ * (1 - b) := by
    funext b
    simp [backward_apply,det,Complex.mul_conj]
  rw [he]
  have hc : ContDiffAt ℝ ∞ (fun b : ℂ => conj b) 0 := Complex.conjCLE.contDiff.contDiffAt
  exact ((contDiffAt_const.sub (contDiffAt_id.mul hc)).inv (by simp)).mul
    (contDiffAt_const.sub contDiffAt_id)

theorem ctw_axis_smooth (hπ : ContDiffAt ℝ ∞ π 0)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (fun p : U × ℂ => (p.1,m.localMap i p,m.spatial i p
      (backward (higgsFactor * (F.m (π p.1 - π 0)).v i p.2) 1))) (0,z) := by
  let x := ((0:U),z)
  let b := fun p : U × ℂ => higgsFactor * (F.m (π p.1 - π 0)).v i p.2
  have hb : ContDiffAt ℝ ∞ b x := by
    have h : ContDiffAt ℝ ∞ (fun p : M × ℂ => (F.m p.1).v i p.2) (π x.1 - π 0,x.2) := by
      simp only [x,sub_self]
      exact (F.smooth i z hz).of_le (by simp)
    exact contDiffAt_const.mul (h.comp (f:=fun p : U × ℂ => (π p.1 - π 0,p.2)) x
      (((hπ.comp x contDiffAt_fst).sub contDiffAt_const).prodMk contDiffAt_snd))
  have he : b x = 0 := by simp [b,x,F.center i z hz]
  have hk := backward_unit_smooth
  rw [← he] at hk
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (m.localMap i)) x :=
    (m.sm i z hz).fderiv_right (by simp)
  exact contDiffAt_fst.prodMk (((m.sm i z hz).of_le (by simp)).prodMk
    (hd.clm_apply (contDiffAt_const.prodMk (hk.comp x hb))))

theorem ctwField_smooth (hπ : ContDiffAt ℝ ∞ π 0)
    (hf : ∀ i z, z ∈ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
      ContDiffAt ℝ ∞ (fun p => l (R.form i p)) (0,z,1)) :
    SmoothField j 0 (ctwField R m F π) := by
  intro i z hz l
  let a := fun p : U × ℂ => (p.1,m.localMap i p,m.spatial i p
    (backward (higgsFactor * (F.m (π p.1 - π 0)).v i p.2) 1))
  have he : a (0,z) = (0,z,1) := by
    simp only [a,m.base i z hz,m.spatial_base i z hz,sub_self,F.center i z hz,mul_zero]
    simp [backward_apply,det]
  have h := hf i z hz l
  rw [← he] at h
  exact h.comp (f:=a) (0,z) (ctw_axis_smooth m F π hπ i z hz)

theorem ctwAdjoint_smooth {τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (hτ : SmoothAdjoint j 0 τ) : SmoothAdjoint j 0 (ctwAdjoint m τ) := by
  intro v i z hz l
  have h := hτ v i z hz l
  have he : ((0:U),m.localMap i (0,z)) = (0,z) := by rw [m.base i z hz]
  rw [← he] at h
  exact h.comp (f:=fun p : U × ℂ => (p.1,m.localMap i p)) (0,z)
    (contDiffAt_fst.prodMk ((m.sm i z hz).of_le (by simp)))

theorem ctw_negative_smooth [FiniteDimensional ℂ L] {τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (hf : SmoothField j 0 (ctwField R m F π)) (hτ : SmoothAdjoint j 0 (ctwAdjoint m τ)) :
    SmoothField j 0 (fun y i z => -ctwField R m F π y i z) ∧
    SmoothField j 0 (fun y i z => ctwAdjoint m τ y i z (-ctwField R m F π y i z)) := by
  suffices h : SmoothField j 0 (fun y i z => -ctwField R m F π y i z) from
    ⟨h,hτ.apply h⟩
  intro i z hz l
  simp only [map_neg]
  exact (hf i z hz l).neg

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
