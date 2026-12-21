import NonlinearBKNMorphism.Geometry.Subfibrations.CalabiPotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar bound for the Levi form of the radial potential

The identity for the second derivative exhibits the square of the
exhaustion differential. The remaining vertical contribution is
strictly positive on nonzero vertical vectors, even at the zero section.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Calabi
open Filter
open scoped ContDiff Topology


theorem ρ_deriv {r : ℝ} (h : 0 ≤ r) :
    deriv ρ r = (1 / (1+r)) / (1 + Real.log (1+r)) := by
  have ht : HasDerivAt (fun t : ℝ => 1+t) 1 r := (hasDerivAt_id' r).const_add 1
  have hu := (ht.log (by positivity)).const_add 1
  exact (hu.log (one_add_log_pos h).ne').deriv

private theorem slope {r : ℝ} (h : 0 < 1+r) (k : 0 < 1 + Real.log (1+r)) :
    deriv φ r = (2 - 1 / (1 + Real.log (1+r))) / (1+r) := by
  have ht : HasDerivAt (fun t : ℝ => 1+t) 1 r := (hasDerivAt_id' r).const_add 1
  have hu := ht.log h.ne'
  have he := ((hu.const_add 1).log k.ne')
  refine ((hu.const_mul 2).sub he).deriv.trans ?_
  change 2 * (1 / (1+r)) - (1 / (1+r)) / (1 + Real.log (1+r)) = _
  field_simp

theorem φ_deriv {r : ℝ} (h : 0 ≤ r) :
    deriv φ r = (2 - 1 / (1 + Real.log (1+r))) / (1+r) :=
  slope (by positivity) (one_add_log_pos h)

/-- The exact amount of the radial second derivative reserved for completeness. -/
theorem φ_second {r : ℝ} (h : 0 ≤ r) :
    deriv (deriv φ) r = (deriv ρ r)^2 - deriv φ r / (1+r) := by
  have hp : 0 < 1+r := by positivity
  have hq := one_add_log_pos h
  have ht : HasDerivAt (fun t : ℝ => 1+t) 1 r := (hasDerivAt_id' r).const_add 1
  have hu := (ht.log hp.ne').const_add 1
  have hv := ((hasDerivAt_const r (1 : ℝ)).div hu hq.ne').const_sub 2
  have he : deriv φ =ᶠ[𝓝 r] fun t => (2 - 1 / (1 + Real.log (1+t))) / (1+t) := by
    filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hp),
      hu.continuousAt.eventually (lt_mem_nhds hq)] with t ht' hu'
    exact slope ht' hu'
  rw [he.deriv_eq,ρ_deriv h,φ_deriv h]
  refine (hv.div ht hp.ne').deriv.trans ?_
  simp only [Pi.div_apply,zero_mul,zero_sub,one_mul,neg_div,neg_neg,mul_one]
  field_simp

theorem φ_deriv_pos {r : ℝ} (h : 0 ≤ r) : 0 < deriv φ r := by
  have hp : 1 ≤ 1 + Real.log (1+r) :=
    le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right h))
  rw [φ_deriv h]
  exact div_pos (sub_pos.mpr ((div_le_self zero_le_one hp).trans_lt (by norm_num)))
    (by positivity)

theorem φ_slope_bound {r : ℝ} (h : 0 ≤ r) : deriv φ r * r ≤ 2 := by
  have hp : 0 < 1+r := by positivity
  have hq := one_add_log_pos h
  calc
    _ ≤ deriv φ r * (1+r) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (φ_deriv_pos h).le
    _ ≤ 2 := by
      rw [φ_deriv h,div_mul_cancel₀ _ hp.ne']
      exact sub_le_self _ (by positivity)

theorem scalar {r q a b c V K : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hc : 0 ≤ c) (hV : 0 ≤ V)
    (hK : K ≤ c*q*r) (hCS : a^2+b^2 ≤ 4*r*V) :
    let T := deriv φ r * (4*(V-K)) + deriv (deriv φ) r * (a^2+b^2) + (1+8*c)*q
    q + (deriv ρ r * a)^2 ≤ T ∧ (0 < q ∨ 0 < V → 0 < T) := by
  intro T
  have hp : 0 < 1+r := by positivity
  have hd := φ_deriv_pos hr
  have hm : 0 < deriv φ r / (1+r) := div_pos hd hp
  have h₁ : deriv φ r * K ≤ 2 * (c*q) := by
    calc
      _ ≤ deriv φ r * (c*q*r) := mul_le_mul_of_nonneg_left hK hd.le
      _ = (deriv φ r * r) * (c*q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (φ_slope_bound hr) (mul_nonneg hc hq)
  have h₂ := mul_le_mul_of_nonneg_left hCS hm.le
  have h₃ : 4 * deriv φ r * V =
      deriv φ r / (1+r) * (4*r*V) + 4 * (deriv φ r / (1+r)) * V := by
    field_simp
    ring
  have he : q + (deriv ρ r * a)^2 + 4 * (deriv φ r / (1+r)) * V ≤ T := by
    unfold T
    rw [φ_second hr]
    linarith only [h₁,h₂,h₃,sq_nonneg (deriv ρ r * b)]
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans he,fun h => ?_⟩
  exact lt_of_lt_of_le (by rcases h with h|h <;> positivity) he

end NonlinearBKNMorphism.Subfibrations.Calabi
