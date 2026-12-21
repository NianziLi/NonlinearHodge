import Batteries.Tactic.OpenPrivate
import NonlinearBKNMorphism.Examples.ProjectiveRadial

/-!
# Hamiltonians of projective unitary actions

For an arbitrary skew-Hermitian operator, the imaginary part of its
Rayleigh quotient is a potential for the infinitesimal action. The
calculation uses the actual dual tautological curvature and allows
any choice of homogeneous lift of the two projective velocities.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subbundles.Projective537

open scoped InnerProductSpace LinearAlgebra.Projectivization ContDiff

variable {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →L[ℂ] E) {z : E}

def ratio (z : E) : ℂ := ⟪z,L z⟫_ℂ / ⟪z,z⟫_ℂ

def potential (z : E) : ℝ := (ratio L z).im / (2 * Real.pi)

def projectivePotential (p : ℙ ℂ E) : ℝ := (rayleigh L.toLinearMap p).im / (2 * Real.pi)

theorem projectivePotential_mk (hz : z ≠ 0) :
    projectivePotential L (Projectivization.mk ℂ z hz) = potential L z := by
  rw [projectivePotential,rayleigh_mk,potential,ratio,inner_self_eq_norm_sq_to_K]
  rfl

theorem ratio_smooth (hz : z ≠ 0) : ContDiffAt ℝ ∞ (ratio L) z := by
  have hi : ContDiffAt ℝ ∞ (id : E → E) z := contDiffAt_id
  have hn := hi.inner ℂ (L.restrictScalars ℝ).contDiff.contDiffAt
  have hd := hi.inner ℂ hi
  rw [show ratio L = fun y => ⟪y,L y⟫_ℂ * (⟪y,y⟫_ℂ)⁻¹ from funext fun _ => div_eq_mul_inv _ _]
  exact hn.mul (hd.inv (inner_self_ne_zero.mpr hz))

theorem potential_smooth (hz : z ≠ 0) : ContDiffAt ℝ ∞ (potential L) z :=
  (Complex.imCLM.contDiff.contDiffAt.comp z (ratio_smooth L hz)).div_const _

private theorem ratio_derivative (hz : z ≠ 0) (v : E) :
    ⟪z,z⟫_ℂ * fderiv ℝ (ratio L) z v =
      ⟪z,L v⟫_ℂ + ⟪v,L z⟫_ℂ - ratio L z * (⟪z,v⟫_ℂ + ⟪v,z⟫_ℂ) := by
  have ha := (hasFDerivAt_id (𝕜 := ℝ) z)
  have hd := (ha.inner ℂ ha).fun_mul ((ratio_smooth L hz).differentiableAt (by simp)).hasFDerivAt
  have he := hd.unique ((ha.inner ℂ (L.restrictScalars ℝ).hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by
      change ⟪y,y⟫_ℂ * ratio L y = ⟪y,L y⟫_ℂ
      by_cases h : y = 0
      · simp [h]
      rw [ratio,mul_div_cancel₀ _ (inner_self_ne_zero.mpr h)]))
  have hu := DFunLike.congr_fun he v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at hu
  exact eq_sub_of_add_eq hu

open private weighted_derivative coefficient_numerator from
  NonlinearBKNMorphism.Examples.ProjectiveRadial

variable (A : Gauge B E) {x : B} (h : DifferentiableAt ℝ A x)
    (skew : ∀ u v, ⟪L u,v⟫_ℂ + ⟪u,L v⟫_ℂ = 0)

include h skew in
theorem ratio_contraction (hz : z ≠ 0) (v : E) :
    extDeriv (coefficient A) (x,z) ![(0,L z),(0,v)] = -fderiv ℝ (ratio L) z v := by
  have hn : ⟪z,z⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hz
  have hc : coefficient A (x,z) ![(0,L z)] = ratio L z := by
    apply mul_left_cancel₀ hn
    rw [coefficient_numerator A (x,z) (0,L z),ratio,mul_div_cancel₀ _ hn]
    simp
  have he : extDeriv (coefficient A) (x,z) ![(0,L z),(0,v)] =
      fderiv ℝ (fun y => coefficient A y ![(0,v)]) (x,z) (0,L z) -
      fderiv ℝ (fun y => coefficient A y ![(0,L z)]) (x,z) (0,v) := by
    rw [extDeriv_apply (differentiable_coefficient A h hz), Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]
    rfl
  rw [he]
  apply mul_left_cancel₀ hn
  rw [mul_sub, weighted_derivative A h hz, weighted_derivative A h hz, hc, mul_neg,
    ratio_derivative L hz]
  simp only [map_zero, zero_apply, add_zero, zero_add, inner_zero_right]
  rw [add_comm ⟪z,L z⟫_ℂ,skew z z,mul_zero]
  linear_combination skew z v

include h skew in
theorem potential_contraction (hz : z ≠ 0) (v : E) (a : ℂ) :
    fderiv ℝ (potential L) z v =
      -chernForm ((-1 : ℝ) • coefficient A) (x,z) (0,L z - a • z) (0,v) := by
  have ha : ((0 : B),L z - a • z) = (0,L z) - (0,a • z) := Prod.ext (sub_zero _).symm rfl
  have hv : ((0 : B),v) = (0,v) - (0,(0 : ℂ) • z) := by simp
  have hd := (Complex.imCLM.hasFDerivAt.comp z
    ((ratio_smooth L hz).differentiableAt (by simp)).hasFDerivAt).mul_const (2 * Real.pi)⁻¹
  rw [ha,hv,chern_radial A h hz,chernForm,extDeriv_smul,neg_smul,one_smul,
    ContinuousAlternatingMap.neg_apply,ratio_contraction L A h skew hz, neg_neg]
  have hq : potential L = fun y => Complex.imCLM (ratio L y) * (2 * Real.pi)⁻¹ :=
    funext fun _ => div_eq_mul_inv _ _
  rw [hq,div_eq_mul_inv]
  simpa [mul_comm] using DFunLike.congr_fun hd.fderiv v

end NonlinearBKNMorphism.Subbundles.Projective537
