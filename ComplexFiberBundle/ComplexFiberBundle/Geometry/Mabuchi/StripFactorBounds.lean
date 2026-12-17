import ComplexFiberBundle.Geometry.Mabuchi.StripFactor
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}

open Metric Real

theorem exists_strip_cutoff (z : Coord n) {r D : ℝ} (hr : 0 < r) (hD : 0 < D) :
    ∃ β : Coord n → ℝ, ContDiff ℝ ∞ β ∧ (∀ w, 0 ≤ β w ∧ β w ≤ D) ∧
      (∀ w ∈ closedBall z (3*r/2), β w = 0) ∧ (∀ w, dist w z = 2*r → β w = D) := by
  let φ : ContDiffBump z := ⟨3*r/2,2*r,by positivity,by linarith⟩
  refine ⟨fun w => D * (1 - φ w),contDiff_const.mul (contDiff_const.sub φ.contDiff),?_,?_,?_⟩
  · intro w
    exact ⟨mul_nonneg hD.le (sub_nonneg.mpr φ.le_one),mul_le_of_le_one_right hD.le
      (sub_le_self _ φ.nonneg)⟩
  · intro w hw
    simp only [φ.one_of_mem_closedBall hw,sub_self,mul_zero]
  · intro w hw
    simp only [φ.zero_of_le_dist hw.ge,sub_zero,mul_one]

private lemma strip_norm_sq (d : ℝ × Coord n) :
    ‖d‖^2 ≤ d.1^2 + ‖d.2‖^2 ∧ d.1^2 + ‖d.2‖^2 ≤ 2*‖d‖^2 := by
  rw [Prod.norm_def,Real.norm_eq_abs]
  rcases le_total |d.1| ‖d.2‖ with h|h
  · rw [max_eq_right h]
    have hh := pow_le_pow_left₀ (abs_nonneg d.1) h 2
    rw [sq_abs] at hh
    constructor <;> linarith [sq_nonneg d.1]
  rw [max_eq_left h,sq_abs]
  have hh := pow_le_pow_left₀ (norm_nonneg d.2) h 2
  rw [sq_abs] at hh
  constructor <;> linarith [sq_nonneg ‖d.2‖]

private lemma strip_power_compare {t m A p : ℝ} (ht : 0 ≤ t) (hm : 0 ≤ m) (hA : 1 < A)
    (hl : t^2 ≤ A*m) (hu : m ≤ A*t^2) (hp : p=1 ∨ p=2) :
    t^p ≤ A * (√m)^p ∧ (√m)^p ≤ A * t^p := by
  rcases hp with rfl|rfl
  · rw [Real.rpow_one,Real.rpow_one]
    have ha : A ≤ A^2 := by nlinarith
    constructor
    · apply (sq_le_sq₀ ht (by positivity : 0 ≤ A * √m)).mp
      rw [mul_pow,Real.sq_sqrt hm]
      exact hl.trans (mul_le_mul_of_nonneg_right ha hm)
    · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ A * t)).mp
      rw [mul_pow,Real.sq_sqrt hm]
      exact hu.trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  rw [Real.rpow_two,Real.rpow_two,Real.sq_sqrt hm]
  exact ⟨hl,hu⟩

/-- A single constant compares the weighted penalty with the product norm
of the shift, for both powers and for every choice of cutoff. -/
theorem stripFactor_bounds (hΩ : Kahler Ω) (c : Patch n Y) {K : Set (Coord n)}
    (hk : IsCompact K) (hs : K ⊆ c.dom) :
    ∃ C : ℝ, 1 < C ∧ ∀ (β : Coord n → ℝ) (p : ℝ), p=1 ∨ p=2 → ∀ L : ℝ, 0 < L →
      ∀ x ∈ Icc (0:ℝ) 1 ×ˢ K, ∀ d : ℝ × Coord n,
      L*exp (β x.2)*‖d‖^p/C ≤ stripFactor Ω c β p L x d ∧
      stripFactor Ω c β p L x d ≤ C*L*exp (β x.2)*‖d‖^p := by
  obtain ⟨B,hB,hb⟩ := stripMetric_bounds hΩ c hk hs
  have hb₀ : 0 < B := zero_lt_one.trans hB
  let A := 2*B
  have hA : 1 < A := by unfold A; linarith
  have he : 1 < exp 1 := by simp
  have hac : A ≤ A * exp 1 := le_mul_of_one_le_right (zero_lt_one.trans hA).le he.le
  refine ⟨A * exp 1,hA.trans_le hac,?_⟩
  intro β p hp L hL x hx d
  let m := stripMetric Ω c x.2 d.1 d.2
  obtain ⟨hl,hu,_⟩ := hb x.2 hx.2 d.1 d.2
  have hm : 0 ≤ m := le_trans (by positivity) hl
  obtain ⟨h₁,h₂⟩ := strip_norm_sq d
  have hl' : ‖d‖^2 ≤ A*m :=
    h₁.trans (((inv_mul_le_iff₀ hb₀).mp hl).trans
      (mul_le_mul_of_nonneg_right (by unfold A; linarith) hm))
  have hu' : m ≤ A * ‖d‖^2 := by
    apply hu.trans
    unfold A
    exact (mul_le_mul_of_nonneg_left h₂ hb₀.le).trans_eq (by ring)
  obtain ⟨h₃,h₄⟩ := strip_power_compare (norm_nonneg d) hm hA hl' hu' hp
  have h₅ : exp (β x.2) ≤ exp (β x.2 - x.1^2) * exp 1 := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [hx.1.1,hx.1.2]
  have h₆ : exp (β x.2 - x.1^2) ≤ exp (β x.2) :=
    Real.exp_le_exp.mpr (sub_le_self _ (sq_nonneg _))
  change L * exp (β x.2) * ‖d‖^p / (A * exp 1) ≤ L * exp (β x.2 - x.1^2) * (√m)^p ∧
    L * exp (β x.2 - x.1^2) * (√m)^p ≤ A * exp 1 * L * exp (β x.2) * ‖d‖^p
  constructor
  · rw [div_le_iff₀ (zero_lt_one.trans (hA.trans_le hac))]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left h₅ hL.le) h₃
      (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq
    ring
  · have h₇ := h₄.trans (mul_le_mul_of_nonneg_right hac (Real.rpow_nonneg (norm_nonneg d) p))
    apply (mul_le_mul (mul_le_mul_of_nonneg_left h₆ hL.le) h₇
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by positivity)).trans_eq
    ring

theorem strip_cutoff_finite {I : Type*} (z : I → Coord n) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    {D : ℝ} (hD : 0 < D) :
    ∃ β : I → Coord n → ℝ, ∀ i, ContDiff ℝ ∞ (β i) ∧
      (∀ w, 0 ≤ β i w ∧ β i w ≤ D) ∧
      (∀ w ∈ closedBall (z i) (3*r i/2), β i w = 0) ∧
      (∀ w, dist w (z i) = 2*r i → β i w = D) := by
  choose β hβ using fun i => exists_strip_cutoff (z i) (hr i) hD
  exact ⟨β,hβ⟩

theorem stripFactor_bounds_finite (hΩ : Kahler Ω) {I : Type*} [Finite I]
    (c : I → Patch n Y) (z : I → Coord n) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hd : ∀ i, closedBall (z i) (8*r i) ⊆ (c i).dom) :
    ∃ C : ℝ, 1 < C ∧ ∀ i (β : Coord n → ℝ) (p : ℝ), p=1 ∨ p=2 → ∀ L : ℝ, 0 < L →
      ∀ x ∈ Icc (0:ℝ) 1 ×ˢ closedBall (z i) (2*r i), ∀ d : ℝ × Coord n,
      L*exp (β x.2)*‖d‖^p/C ≤ stripFactor Ω (c i) β p L x d ∧
      stripFactor Ω (c i) β p L x d ≤ C*L*exp (β x.2)*‖d‖^p := by
  have hs (i : I) : closedBall (z i) (2*r i) ⊆ (c i).dom :=
    (closedBall_subset_closedBall (by linarith [hr i])).trans (hd i)
  choose A hA ha using fun i => stripFactor_bounds hΩ (c i) (isCompact_closedBall _ _) (hs i)
  obtain ⟨B,hB⟩ := (finite_range A).bddAbove
  let C := max 2 B
  have hc (i : I) : A i ≤ C := (hB (mem_range_self i)).trans (le_max_right _ _)
  refine ⟨C,(by unfold C; exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _)),?_⟩
  intro i β p hp L hL x hx d
  obtain ⟨hl,hu⟩ := ha i β p hp L hL x hx d
  have hp' := Real.rpow_nonneg (norm_nonneg d) p
  constructor
  · exact (div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans (hA i)) (hc i)).trans hl
  exact hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc i) hL.le) (exp_pos _).le) hp')

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
