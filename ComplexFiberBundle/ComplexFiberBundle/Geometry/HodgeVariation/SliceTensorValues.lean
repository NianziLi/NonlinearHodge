import ComplexFiberBundle.Geometry.HodgeVariation.SliceMotionSpeed
import ComplexFiberBundle.Geometry.Energy.JointVertical
import ComplexFiberBundle.Geometry.HodgeVariation.PullbackVelocityFormula

noncomputable section
open Complex LieAlgebra Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet.Coordinates
open ComplexFiberBundle.Geometry.Energy.VerticalHarmonic
namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

variable {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : U → E}
    {r : E → (ι → ℂ → ℂ) × (ι → ℂ → L) × (ι → ℂ → L)}

/-- Values of the complex structure and Higgs form in central frames.
Axis evaluations depend linearly on the increment with a varying
coefficient that is differentiable at the origin. -/
structure SliceValues (P : HiggsData J) (σ : U → E)
    (r : E → (ι → ℂ → ℂ) × (ι → ℂ → L) × (ι → ℂ → L)) where
  base : ι → U × ℂ × ℂ → ℂ
  form : ι → U × ℂ × ℂ → L
  base_zero : ∀ i z, z ∈ (j.e i).target → ∀ d : ℂ, base i (0,z,d) = d * I
  form_zero : ∀ i z, z ∈ (j.e i).target → ∀ d : ℂ, form i (0,z,d) = d • P.H.a i z
  base_regular : ∀ i z, z ∈ (j.e i).target → DifferentiableAt ℝ (base i) (0,z,1)
  form_regular : ∀ i z, z ∈ (j.e i).target → ∀ ℓ : L →ₗ[ℂ] ℂ,
    DifferentiableAt ℝ (fun x => ℓ (form i x)) (0,z,1)
  base_coord : ∀ i z, z ∈ (j.e i).target → ∃ e : U → E →L[ℝ] ℂ,
    DifferentiableAt ℝ e 0 ∧ (∀ u, e 0 u = (r u).1 i z) ∧
    ∀ᶠ x in 𝓝 (0:U), base i (x,z,1) = I + e x (σ x - σ 0)
  form_coord : ∀ i z, z ∈ (j.e i).target → ∀ ℓ : L →ₗ[ℂ] ℂ, ∃ e : U → E →L[ℝ] ℂ,
    DifferentiableAt ℝ e 0 ∧ (∀ u, e 0 u = ℓ ((r u).2.2 i z + (r u).1 i z • higgsPart P i z)) ∧
    ∀ᶠ x in 𝓝 (0:U), ℓ (form i (x,z,1)) = ℓ (P.H.a i z) + e x (σ x - σ 0)

namespace SliceValues
variable (R : SliceValues P σ r) (M : SliceMotion j U)

def pulled (i : ι) (x : U) (z : ℂ) :=
  R.form i (x,M.localMap i (x,z),M.spatial i (x,z) 1)

def intertwines (i : ι) (x : U) (z : ℂ) : Prop :=
  R.base i (x,M.localMap i (x,z),M.spatial i (x,z) 1) = M.spatial i (x,z) I

theorem pulled_zero (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    R.pulled M i 0 z = P.H.a i z := by
  rw [pulled,M.base i z hz,M.spatial_base i z hz,R.form_zero i z hz,one_smul]

variable {γ : ℝ → U} {a : U} (h₀ : γ 0 = 0) (h : HasDerivAt γ a 0)
    (hσ : DifferentiableAt ℝ σ 0)

include h₀ h hσ in
theorem linear_axis_rate {F : U → ℂ} (e : U → E →L[ℝ] ℂ) (c : ℂ)
    (de : DifferentiableAt ℝ e 0)
    (he : ∀ᶠ x in 𝓝 0, F x = c + e x (σ x - σ 0)) :
    HasDerivAt (fun t => F (γ t)) (e 0 (fderiv ℝ σ 0 a)) 0 := by
  have hd : HasFDerivAt σ (fderiv ℝ σ 0) (γ 0) := by rw [h₀]; exact hσ.hasFDerivAt
  have ht : Tendsto γ (𝓝 0) (𝓝 0) := h₀ ▸ h.continuousAt.tendsto
  have hs := (hd.comp_hasDerivAt (0:ℝ) h).sub_const (σ 0)
  have de' : HasFDerivAt e (fderiv ℝ e 0) (γ 0) := by rw [h₀]; exact de.hasFDerivAt
  have hh := ((de'.comp_hasDerivAt (0:ℝ) h).clm_apply hs).const_add c
  simp only [Function.comp_apply,h₀,sub_self,map_zero,zero_add] at hh
  exact hh.congr_of_eventuallyEq (ht.eventually he)

include h₀ h hσ in
theorem axis_speed (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    HasDerivAt (fun t => R.base i (γ t,z,1)) ((r (fderiv ℝ σ 0 a)).1 i z) 0 := by
  obtain ⟨e,de,hr,hv⟩ := R.base_coord i z hz
  rw [← hr]
  exact linear_axis_rate h₀ h hσ (F := fun x => R.base i (x,z,1)) e I de hv

include h₀ h hσ in
theorem base_rate (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (he : ∀ᶠ t in 𝓝 0, R.intertwines M i (γ t) z) :
    (r (fderiv ℝ σ 0 a)).1 i z = fderiv ℝ ((M.velocity a).v i) z I -
      I * fderiv ℝ ((M.velocity a).v i) z 1 := by
  have hs := R.axis_speed h₀ h hσ i z hz
  have hd := M.mark_rate h₀ h hz (R.base i) (R.base_regular i z hz) hs
    (fun _ => I) (differentiableAt_const I) (R.base_zero i)
  have hb := hd.unique ((M.spatial_derivative i z hz I h₀ h).congr_of_eventuallyEq he)
  have ha := ((M.velocity a).smooth i z hz).differentiableAt (by simp)
  rw [fderiv_fun_mul ha (differentiableAt_const I)] at hb
  simp [smul_eq_mul] at hb
  exact eq_sub_of_add_eq hb

include h₀ h hσ in
theorem form_rate (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (ℓ : L →ₗ[ℂ] ℂ) :
    let b := r (fderiv ℝ σ 0 a)
    HasDerivAt (fun t => ℓ (R.pulled M i (γ t) z))
      (ℓ (b.2.2 i z + b.1 i z • higgsPart P i z) +
        fderiv ℝ (fun y => (M.velocity a).v i y * ℓ (P.H.a i y)) z 1) 0 := by
  intro b
  obtain ⟨e,de,hr,hv⟩ := R.form_coord i z hz ℓ
  have hs := linear_axis_rate h₀ h hσ (F := fun x => ℓ (R.form i (x,z,1))) e (ℓ (P.H.a i z)) de hv
  rw [hr] at hs
  exact M.mark_rate h₀ h hz (fun x => ℓ (R.form i x)) (R.form_regular i z hz ℓ) hs
    (fun y => ℓ (P.H.a i y)) (P.H.hol i z hz ℓ)
    (fun y hy d => by rw [R.form_zero i y hy,map_smul,smul_eq_mul])

end SliceValues

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
end
