import ComplexFiberBundle.Geometry.HodgeVariation.NormalizedCTWSlice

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

/-- Evaluate the pulled-back one-form on the vector dual to the
moving coframe. Both the change of marking and the change of type
are included in the argument of the original form. -/
def ctwField (y : U) (i : ι) (z : ℂ) : L :=
  R.form i (y,m.localMap i (y,z),m.spatial i (y,z)
    (backward (higgsFactor * (F.m (π y - π 0)).v i z) 1))

/-- The compact adjoint is a zero-form in the chosen frame. -/
def ctwAdjoint (m : SliceMotion j U) (τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L)
    (y : U) (i : ι) (z : ℂ) : L →ₛₗ[starRingEnd ℂ] L :=
  τ y i (m.localMap i (y,z))

theorem ctwField_zero (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ctwField R m F π 0 i z = P.H.a i z := by
  rw [ctwField,sub_self,F.center i z hz,mul_zero,m.base i z hz,m.spatial_base i z hz,
    R.form_zero i z hz]
  simp [backward_apply,det]

theorem ctwField_constant_base {y : U} (he : π y = π 0) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) : ctwField R m F π y i z = R.pulled m i y z := by
  rw [ctwField,he,sub_self,F.center i z hz,mul_zero,SliceValues.pulled]
  simp [backward_apply,det]

/-- Uniqueness of the coefficient in the moving coframe. -/
theorem ctwField_of_coframe {y : U} {i : ι} {z : ℂ} {q : L}
    (hs : ‖higgsFactor * (F.m (π y - π 0)).v i z‖ < 1)
    (h : ∀ v : ℂ, R.form i (y,m.localMap i (y,z),m.spatial i (y,z) v) =
      coframe (higgsFactor * (F.m (π y - π 0)).v i z) v • q) :
    ctwField R m F π y i z = q := by
  rw [ctwField,h,forward_back hs,one_smul]

private theorem backward_unit_regular :
    ContDiffAt ℝ 2 (fun b => backward b 1) 0 := by
  have he : (fun b => backward b 1) = fun b : ℂ => (1 - b * conj b)⁻¹ * (1 - b) := by
    funext b
    simp [backward_apply,det,Complex.mul_conj]
  rw [he]
  have hc : ContDiffAt ℝ 2 (fun b : ℂ => conj b) 0 := Complex.conjCLE.contDiff.contDiffAt
  exact ((contDiffAt_const.sub (contDiffAt_id.mul hc)).inv (by simp)).mul
    (contDiffAt_const.sub contDiffAt_id)

theorem ctw_axis_regular (hπ : ContDiffAt ℝ 2 π 0)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ 2 (fun p : U × ℂ => (p.1,m.localMap i p,m.spatial i p
      (backward (higgsFactor * (F.m (π p.1 - π 0)).v i p.2) 1))) (0,z) := by
  let x := ((0:U),z)
  let b := fun p : U × ℂ => higgsFactor * (F.m (π p.1 - π 0)).v i p.2
  have hb : ContDiffAt ℝ 2 b x := by
    have h : ContDiffAt ℝ 2 (fun p : M × ℂ => (F.m p.1).v i p.2) (π x.1 - π 0,x.2) := by
      simp only [x,sub_self]
      exact (F.smooth i z hz).of_le (by simp)
    exact contDiffAt_const.mul (h.comp (f:=fun p : U × ℂ => (π p.1 - π 0,p.2)) x
      (((hπ.comp x contDiffAt_fst).sub contDiffAt_const).prodMk contDiffAt_snd))
  have he : b x = 0 := by simp [b,x,F.center i z hz]
  have hk := backward_unit_regular
  rw [← he] at hk
  have hd : ContDiffAt ℝ 2 (fderiv ℝ (m.localMap i)) x :=
    (m.sm i z hz).fderiv_right (by simp)
  exact contDiffAt_fst.prodMk (((m.sm i z hz).of_le (by simp)).prodMk
    (hd.clm_apply (contDiffAt_const.prodMk (hk.comp x hb))))

theorem ctwField_regular (hπ : ContDiffAt ℝ 2 π 0)
    (hf : ∀ i z, z ∈ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
      ContDiffAt ℝ 2 (fun p => l (R.form i p)) (0,z,1)) :
    RegularField j 0 (ctwField R m F π) := by
  intro i z hz l
  let a := fun p : U × ℂ => (p.1,m.localMap i p,m.spatial i p
    (backward (higgsFactor * (F.m (π p.1 - π 0)).v i p.2) 1))
  have he : a (0,z) = (0,z,1) := by
    simp only [a,m.base i z hz,m.spatial_base i z hz,sub_self,F.center i z hz,mul_zero]
    simp [backward_apply,det]
  have h := hf i z hz l
  rw [← he] at h
  exact h.comp (f:=a) (0,z) (ctw_axis_regular m F π hπ i z hz)

theorem ctwAdjoint_regular {τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (hτ : RegularAdjoint j 0 τ) : RegularAdjoint j 0 (ctwAdjoint m τ) := by
  intro v i z hz l
  have h := hτ v i z hz l
  have he : ((0:U),m.localMap i (0,z)) = (0,z) := by rw [m.base i z hz]
  rw [← he] at h
  exact h.comp (f:=fun p : U × ℂ => (p.1,m.localMap i p)) (0,z)
    (contDiffAt_fst.prodMk ((m.sm i z hz).of_le (by simp)))

theorem ctw_negative_regular [FiniteDimensional ℂ L] {τ : U → ι → ℂ → L →ₛₗ[starRingEnd ℂ] L}
    (hf : RegularField j 0 (ctwField R m F π)) (hτ : RegularAdjoint j 0 (ctwAdjoint m τ)) :
    RegularField j 0 (fun y i z => -ctwField R m F π y i z) ∧
    RegularField j 0 (fun y i z => ctwAdjoint m τ y i z (-ctwField R m F π y i z)) := by
  suffices h : RegularField j 0 (fun y i z => -ctwField R m F π y i z) from
    ⟨h,hτ.apply h⟩
  intro i z hz l
  simp only [map_neg]
  exact (hf i z hz l).neg

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
