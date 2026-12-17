import ComplexFiberBundle.Geometry.HodgeVariation.SliceTensorValues
import ComplexFiberBundle.Geometry.HodgeVariation.SliceMarkGauge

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
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

variable {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : U → E}
    {r : E → (ι → ℂ → ℂ) × (ι → ℂ → L) × (ι → ℂ → L)}

variable [T2Space X] [CompactSpace X]

/-- In the transported frame the change of the curve cancels the base
component of the infinitesimal pullback. What remains in the Higgs
component is the prescribed vertical velocity and a pointwise bracket. -/
theorem SliceValues.vertical_velocity (R : SliceValues P σ r) (M : SliceMotion j U)
    {g : ℕ} (hg : HasGenus X g) (h2 : 2 ≤ g) (C : HitchinConnection P D)
    {γ : ℝ → U} {a : U} (h₀ : γ 0 = 0) (h : HasDerivAt γ a 0)
    (hσ : DifferentiableAt ℝ σ 0) (u : jointCycles P)
    (hu : u.val = r (fderiv ℝ σ 0 a)) (v : V P)
    (hv : (jointGauges P).mkQ u = fiberMap P (toClass P v))
    (he : ∀ i z, z ∈ (j.e i).target → ∀ᶠ t in 𝓝 0, R.intertwines M i (γ t) z) :
    ∃ s : ι → ℂ → L, ∀ i z, z ∈ (j.e i).target → ∀ ℓ : L →ₗ[ℂ] ℂ,
      HasDerivAt (fun t => ℓ (R.pulled M i (γ t) z))
        (ℓ (v.val.2 i z + ⁅P.H.a i z,s i z⁆)) 0 := by
  obtain ⟨W,s,hw⟩ := marking_gauge C u v hv
  have hW := marking_velocity_unique hg h2 W (M.velocity a) (by
    intro i z hz
    refine (hw i z hz).1.trans ?_
    rw [hu]
    exact R.base_rate M h₀ h hσ i z hz (he i z hz))
  refine ⟨s,?_⟩
  intro i z hz ℓ
  have h₁ := R.form_rate M h₀ h hσ i z hz ℓ
  have h₂ := (hw i z hz).2 ℓ
  let f := fun y => ℓ (W.v i y • P.H.a i y)
  have h₃ : (fun y => (M.velocity a).v i y * ℓ (P.H.a i y)) =ᶠ[𝓝 z] -f := by
    filter_upwards [(j.e i).open_target.eventually_mem hz] with y hy
    rw [hW i y hy,neg_mul]
    change _ = -ℓ (W.v i y • P.H.a i y)
    rw [map_smul,smul_eq_mul]
  dsimp only at h₁
  rw [← hu,h₃.fderiv_eq,fderiv_neg,neg_apply] at h₁
  apply h₁.congr_deriv
  rw [map_add,map_add]
  rw [map_sub] at h₂
  unfold f
  linear_combination -h₂

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
end
