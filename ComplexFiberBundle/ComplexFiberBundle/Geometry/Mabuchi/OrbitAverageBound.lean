import ComplexFiberBundle.Geometry.Mabuchi.PolarizedGeodesicOrbit
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {ν μ : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure μ]

theorem compactIntegral {u : Y → ℝ} (hu : Continuous u) : Integrable u ν :=
  hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A change of volume on compact Y, written as its action on continuous functions. -/
def RelativeDensity (ν μ : Measure Y) (d : Y → ℝ) : Prop :=
  Continuous d ∧ ∀ u : Y → ℝ, Continuous u →
    (∫ y, u y ∂μ) = ∫ y, d y * u y ∂ν

/-- Completing a square controls a displaced center on the nonpositive
sublevel, without any uniform lower bound on the density. -/
theorem offset_bound {d : Y → ℝ} (hd : RelativeDensity ν μ d)
    {K : ℝ} (hK : 0 < K) (hV : (∫ y, d y ^ 2 ∂ν) ≤ K * μ.real univ)
    (u : Y → ℝ) (hu : Continuous u) (hm : (∫ y, u y ∂μ) ≤ 0) (a : ℝ) :
    (max a 0)^2 * μ.real univ ≤ K * (∫ y, (u y - a)^2 ∂ν) := by
  by_cases ha : a ≤ 0
  · rw [max_eq_right ha,zero_pow (by decide),zero_mul]
    exact mul_nonneg hK.le (integral_nonneg fun _ => sq_nonneg _)
  have hp := lt_of_not_ge ha
  rw [max_eq_left hp.le]
  have hc := hd.1
  have hs : 0 ≤ (∫ y, a^2 * d y^2 + K^2 * (u y-a)^2 + 2*a*K * (d y * (u y-a)) ∂ν) := by
    apply integral_nonneg
    intro y
    change 0 ≤ _
    nlinarith only [sq_nonneg (a*d y + K*(u y-a))]
  rw [integral_add (compactIntegral (by fun_prop))
    (compactIntegral (by fun_prop)),
    integral_add (compactIntegral (by fun_prop))
    (compactIntegral (by fun_prop)),integral_const_mul,integral_const_mul,integral_const_mul,
    ← hd.2 (fun y => u y-a) (hu.sub continuous_const),integral_sub (compactIntegral hu)
    (integrable_const a),integral_const,smul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ hK
  nlinarith only [hs,mul_le_mul_of_nonneg_left hV (sq_nonneg a),
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*a*K by positivity) hm]

theorem sublevel_bound {d : Y → ℝ} (hd : RelativeDensity ν μ d)
    (hV : μ.real univ = ν.real univ) (hpos : 0 < ν.real univ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v u : Y → ℝ), Continuous v → Continuous u →
      (∀ y, v y ≤ u y) → (∫ y, u y ∂μ) ≤ 0 → ∀ a : ℝ,
      (∫ y, (max (v y) 0)^2 ∂ν) ≤ C * (∫ y, (u y - a)^2 ∂ν) := by
  let K := (∫ y, d y ^ 2 ∂ν) / ν.real univ + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos
    (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hpos.le) one_pos
  have hb : (∫ y, d y ^ 2 ∂ν) ≤ K * μ.real univ := by
    rw [hV,← div_le_iff₀ hpos]
    exact le_add_of_nonneg_right zero_le_one
  refine ⟨2 * (K+1),by positivity,?_⟩
  intro v u hv hu hl hm a
  have h := offset_bound hd hK hb u hu hm a
  rw [hV] at h
  have ht : (∫ y, (max (v y) 0)^2 ∂ν) ≤
      ∫ y, 2 * (u y - a)^2 + 2 * (max a 0)^2 ∂ν := by
    apply integral_mono (compactIntegral (by fun_prop)) (compactIntegral (by fun_prop))
    intro y
    change (max (v y) 0)^2 ≤ 2 * (u y - a)^2 + 2 * (max a 0)^2
    have e := hl y
    rcases le_total (v y) 0 with h'|h'
    · rw [max_eq_right h',zero_pow (by decide)]
      positivity
    rw [max_eq_left h']
    have hu' : 0 ≤ u y := h'.trans e
    rcases le_total a 0 with ha|ha
    · rw [max_eq_right ha]
      nlinarith [sq_le_sq' (by linarith : -(u y - a) ≤ v y) (by linarith : v y ≤ u y-a)]
    rw [max_eq_left ha]
    nlinarith [sq_nonneg (u y - 2*a)]
  rw [integral_add (compactIntegral (by fun_prop)) (integrable_const _),
    integral_const_mul,integral_const,smul_eq_mul] at ht
  nlinarith only [h,ht]

end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end
