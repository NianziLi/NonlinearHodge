import ComplexFiberBundle.Geometry.Mabuchi.RoofTaylor

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace ComplexFiberBundle.Geometry.Mabuchi.LocalRoof

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {K r : ℝ}

namespace QuadraticBound

theorem derivative_lipschitz {V : Set E} (hK : 0 ≤ K) (hr : 0 < r)
    (hb : ∀ x ∈ V, QuadraticBound f x K r) (hc : ∀ x ∈ V, ContinuousAt f x)
    (hs : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ < r/2) :
    DifferentiableOn ℝ f V ∧ LipschitzOnWith (Real.toNNReal (3*K)) (fderiv ℝ f) V := by
  have ht (x : E) (hx : x ∈ V) := (hb x hx).taylor hr (hc x hx)
  refine ⟨fun x hx => (ht x hx).1.differentiableWithinAt,?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm,Real.coe_toNNReal _ (by positivity)]
  by_cases h : x = y
  · simp [h]
  let d := x-y
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsmall : ‖d‖ < r/2 := hs x hx y hy
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro z hz
  let k := ‖d‖ • z
  have hk : ‖k‖ = ‖d‖ := by simp [k,norm_smul,hz]
  have hdk : ‖d + k‖ ≤ 2*‖d‖ := by simpa only [hk,two_mul] using norm_add_le d k
  have h₁ := (ht y hy).2 d (by linarith)
  have h₂ := (ht x hx).2 k (by linarith)
  have h₃ := (ht y hy).2 (d + k) (by linarith)
  have eq : y+d = x := by unfold d; abel
  rw [eq] at h₁
  rw [← add_assoc,eq,map_add] at h₃
  have he : K * ‖d + k‖ ^ 2 / 2 ≤ K*(2*‖d‖)^2/2 := by gcongr
  have hj : |(fderiv ℝ f x - fderiv ℝ f y) k| ≤ ‖d‖ * (3*K*‖d‖) := by
    rw [hk] at h₂
    change |fderiv ℝ f x k - fderiv ℝ f y k| ≤ _
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,he]
  rw [← Real.norm_eq_abs,show k = ‖d‖ • z from rfl,map_smul,norm_smul,norm_norm] at hj
  exact le_of_mul_le_mul_left hj hd

end QuadraticBound
end ComplexFiberBundle.Geometry.Mabuchi.LocalRoof
end
