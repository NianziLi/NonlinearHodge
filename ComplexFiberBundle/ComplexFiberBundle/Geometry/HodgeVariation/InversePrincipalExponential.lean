import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Module
import Mathlib.Analysis.Complex.Basic

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {J K : E →L[ℝ] E} {φ θ : E →L[ℝ] Z}


def factor (J K : E →L[ℝ] E) := (2 : ℝ)⁻¹ • (1 - K * J)

def logJ (J K : E →L[ℝ] E) := Ring.inverse (factor J K) * (K - J)

def logForm (J K : E →L[ℝ] E) (φ θ : E →L[ℝ] Z) := θ.comp (factor J K) - φ

def plus (J M : E →L[ℝ] E) := 1 + (2 : ℝ)⁻¹ • (J * M)

def minus (J M : E →L[ℝ] E) := 1 - (2 : ℝ)⁻¹ • (J * M)

def expJ (J M : E →L[ℝ] E) := plus J M * J * Ring.inverse (plus J M)

def expForm (J M : E →L[ℝ] E) (φ ψ : E →L[ℝ] Z) := (φ + ψ).comp (minus J M)

theorem factor_apply (J K : E →L[ℝ] E) (u : E) :
    factor J K u = (2 : ℝ)⁻¹ • (u - K (J u)) := rfl

variable (hJ : ∀ u, J (J u) = -u) (hK : ∀ u, K (K u) = -u)
    (hu : IsUnit (factor J K))

include hJ in
theorem factor_center : factor J J = 1 := by
  ext u
  rw [factor_apply,hJ]
  change _ = u
  module

include hJ hK in
theorem intertwines (u : E) : factor J K (J u) = K (factor J K u) := by
  rw [factor_apply,hJ,factor_apply,map_smul,map_sub,hK,map_neg]
  module

include hu in
theorem factor_logJ (u : E) : factor J K (logJ J K u) = K u - J u := by
  change (factor J K * (Ring.inverse (factor J K) * (K-J))) u = _
  rw [← mul_assoc,Ring.mul_inverse_cancel _ hu,one_mul]
  rfl

include hu in
theorem factor_inj : Function.Injective (factor J K) := by
  intro u v he
  have h := congrArg (fun w : E => Ring.inverse (factor J K) w) he
  change (Ring.inverse (factor J K) * factor J K) u =
    (Ring.inverse (factor J K) * factor J K) v at h
  rw [Ring.inverse_mul_cancel _ hu] at h
  exact h

include hJ hK hu in
theorem anti_log (u : E) : logJ J K (J u) = -J (logJ J K u) := by
  apply factor_inj hu
  rw [factor_logJ hu,map_neg,intertwines hJ hK,factor_logJ hu,map_sub,hK,hJ]
  abel

include hJ hK hu in
theorem minus_eq : minus J (logJ J K) = Ring.inverse (factor J K) := by
  ext u
  apply factor_inj hu
  change factor J K (u - (2 : ℝ)⁻¹ • J (logJ J K u)) =
    (factor J K * Ring.inverse (factor J K)) u
  rw [Ring.mul_inverse_cancel _ hu,map_sub,map_smul,intertwines hJ hK,
    factor_logJ hu,map_sub,hK,factor_apply]
  change _ = u
  module

include hJ hK hu in
theorem plus_unit : IsUnit (plus J (logJ J K)) := by
  have hji : IsUnit J := by
    refine ⟨⟨J,-J,?_,?_⟩,rfl⟩
    · ext u
      change J (-J u) = u
      rw [map_neg,hJ,neg_neg]
    · ext u
      change -J (J u) = u
      rw [hJ,neg_neg]
  have he : plus J (logJ J K) = (-J) * minus J (logJ J K) * J := by
    ext u
    change u + (2 : ℝ)⁻¹ • J (logJ J K u) =
      -J (J u - (2 : ℝ)⁻¹ • J (logJ J K (J u)))
    rw [map_sub,hJ,map_smul,hJ,anti_log hJ hK hu,neg_neg]
    module
  rw [he,minus_eq hJ hK hu]
  exact (hji.neg.mul hu.ringInverse).mul hji

include hJ hK hu in
theorem exp_logJ : expJ J (logJ J K) = K := by
  have he : plus J (logJ J K) * J = K * plus J (logJ J K) := by
    ext u
    have h := factor_logJ hu u
    rw [factor_apply] at h
    change J u + (2 : ℝ)⁻¹ • J (logJ J K (J u)) =
      K (u + (2 : ℝ)⁻¹ • J (logJ J K u))
    rw [anti_log hJ hK hu,map_neg,hJ,neg_neg,map_add,map_smul]
    have hk : K u = (2 : ℝ)⁻¹ • (logJ J K u - K (J (logJ J K u))) + J u :=
      (sub_add_cancel (K u) (J u)).symm.trans (congrArg (· + J u) h.symm)
    rw [hk]
    module
  rw [expJ,he,mul_assoc,Ring.mul_inverse_cancel _ (plus_unit hJ hK hu),mul_one]

include hJ hK hu in
theorem exp_logForm : expForm J (logJ J K) φ (logForm J K φ θ) = θ := by
  ext u
  rw [expForm,logForm,add_sub_cancel,minus_eq hJ hK hu]
  change θ ((factor J K * Ring.inverse (factor J K)) u) = θ u
  rw [Ring.mul_inverse_cancel _ hu]
  rfl

include hJ hK in
theorem type_log (hp : ∀ u, φ (J u) = Complex.I • φ u)
    (ht : ∀ u, θ (K u) = Complex.I • θ u) (u : E) :
    logForm J K φ θ (J u) = Complex.I • logForm J K φ θ u := by
  change θ (factor J K (J u)) - φ (J u) = Complex.I • (θ (factor J K u) - φ u)
  rw [intertwines hJ hK,hp,ht,smul_sub]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
end
