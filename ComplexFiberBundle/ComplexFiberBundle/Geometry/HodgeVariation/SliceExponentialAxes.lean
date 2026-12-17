import ComplexFiberBundle.Geometry.HodgeVariation.InversePrincipalExponential
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
open Complex Filter
open scoped Topology
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {U E D Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {J M K : D →L[ℝ] D}

/-- The exact error term of the Cayley chart factors through the
increment of the complex structure. -/
theorem cayley_difference (hJ : ∀ x, J (J x) = -x) (hM : ∀ x, M (J x) = -J (M x))
    (h : K = expJ J M) (hu : IsUnit (plus J M)) (v : D) :
    K v = J v + factor J K (M v) := by
  have he : K (plus J M v) = plus J M (J v) := by
    change (K * plus J M) v = (plus J M * J) v
    rw [h,expJ,mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]
  change K (v + (2:ℝ)⁻¹ • J (M v)) = J v + (2:ℝ)⁻¹ • J (M (J v)) at he
  rw [hM,map_neg,hJ,neg_neg,map_add,map_smul] at he
  rw [factor_apply,smul_sub,← add_sub_assoc]
  exact eq_sub_of_add_eq he

theorem exponential_base_axis (σ : U → E) (v : D) (π : D →L[ℝ] ℂ)
    (A K : U → D →L[ℝ] D) (m : E →L[ℝ] D) (hJ : ∀ x, J (J x) = -x)
    (h₀ : K 0 = J) (hK : DifferentiableAt ℝ K 0)
    (he : ∀ᶠ t in 𝓝 (0:U), K t = expJ J (A t) ∧ IsUnit (plus J (A t)) ∧
      (∀ x, A t (J x) = -J (A t x)) ∧ A t v = m (σ t - σ 0)) :
    ∃ e : U → E →L[ℝ] ℂ, DifferentiableAt ℝ e 0 ∧
      (∀ u, e 0 u = π (m u)) ∧
      ∀ᶠ t in 𝓝 (0:U), π (K t v) = π (J v) + e t (σ t - σ 0) := by
  have hd : DifferentiableAt ℝ (fun t => factor J (K t)) 0 := by
    unfold factor
    exact ((hK.mul_const J).const_sub 1).const_smul ((2:ℝ)⁻¹)
  refine ⟨fun t => π.comp ((factor J (K t)).comp m),
    (differentiableAt_const π).clm_comp (hd.clm_comp (differentiableAt_const m)),?_,?_⟩
  · intro u
    dsimp only
    rw [h₀,factor_center hJ]
    rfl
  filter_upwards [he] with t ht
  rw [cayley_difference hJ ht.2.2.1 ht.1 ht.2.1 v,map_add,ht.2.2.2]
  rfl

/-- In exponential coordinates the Higgs axis gains the type
correction μΦ/(2i), including its sign. -/
theorem exponential_form_axis (σ : U → E) (v : D)
    (A : U → D →L[ℝ] D) (φ : D →L[ℝ] Z) (ψ : U → D →L[ℝ] Z)
    (m : E →L[ℝ] D) (p : E →L[ℝ] Z) (μ : E → ℂ)
    (hφ : ∀ x, φ (J x) = I • φ x) (hm : ∀ u, φ (m u) = μ u • φ v)
    (h₀ : ψ 0 = 0) (hψ : DifferentiableAt ℝ ψ 0)
    (he : ∀ᶠ t in 𝓝 (0:U), A t v = m (σ t - σ 0) ∧ ψ t v = p (σ t - σ 0))
    (ℓ : Z →L[ℂ] ℂ) :
    ∃ e : U → E →L[ℝ] ℂ, DifferentiableAt ℝ e 0 ∧
      (∀ u, e 0 u = ℓ (p u + μ u • ((1 / (2 * I) : ℂ) • φ v))) ∧
      ∀ᶠ t in 𝓝 (0:U), ℓ (expForm J (A t) φ (ψ t) v) =
        ℓ (φ v) + e t (σ t - σ 0) := by
  let Q := fun t => p - (2:ℝ)⁻¹ • ((φ + ψ t).comp (J.comp m))
  have hq : DifferentiableAt ℝ Q 0 :=
    (differentiableAt_const _).sub (((hψ.const_add φ).clm_comp
      (differentiableAt_const (J.comp m))).const_smul ((2:ℝ)⁻¹))
  refine ⟨fun t => (ℓ.restrictScalars ℝ).comp (Q t),
    (differentiableAt_const _).clm_comp hq,?_,?_⟩
  · intro u
    change ℓ (p u - (2:ℝ)⁻¹ • ((φ + ψ 0) (J (m u)))) = _
    rw [h₀,add_zero,hφ,hm,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
    have hi : (1 / (2 * I) : ℂ) = -(2:ℂ)⁻¹ * I := by
      rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
      ring_nf
      simp
    congr 1
    rw [hi]
    module
  filter_upwards [he] with t ht
  change ℓ ((φ + ψ t) (v - (2:ℝ)⁻¹ • J (A t v))) =
    ℓ (φ v) + ℓ (p (σ t - σ 0) - (2:ℝ)⁻¹ • (φ + ψ t) (J (m (σ t - σ 0))))
  rw [ht.1,map_sub,map_smul,add_apply,ht.2,← map_add,add_sub_assoc]


end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
end
