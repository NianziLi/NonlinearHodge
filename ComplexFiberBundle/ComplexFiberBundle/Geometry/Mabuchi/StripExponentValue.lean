import ComplexFiberBundle.Geometry.Mabuchi.StripFactor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y}

theorem stripFactor_nonneg (Ω : Forms n Y) (c : Patch n Y) (β : Coord n → ℝ)
    (p : ℝ) {L : ℝ} (hL : 0 < L) (y d : ℝ × Coord n) :
    0 ≤ stripFactor Ω c β p L y d :=
  mul_nonneg (mul_nonneg hL.le (Real.exp_pos _).le) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

theorem stripFactor_continuousAt (hΩ : Kahler Ω) (c : Patch n Y)
    {β : Coord n → ℝ} {p : ℝ} (hp : 0 < p) (L : ℝ) (y d : ℝ × Coord n)
    (hy : y.2 ∈ c.dom) (hβ : ContinuousAt β y.2) :
    ContinuousAt (fun q : (ℝ × Coord n) × (ℝ × Coord n) =>
      stripFactor Ω c β p L q.1 q.2) (y,d) := by
  have hm : ContinuousAt (fun q : (ℝ × Coord n) × (ℝ × Coord n) =>
      stripMetric Ω c q.1.2 q.2.1 q.2.2) (y,d) :=
    ((stripMetric_joint hΩ c hy d.1 d.2).comp (y,d)
      (f := fun q : (ℝ × Coord n) × (ℝ × Coord n) => (q.2,q.1.2))
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)).continuousAt
  have he : ContinuousAt (fun q : (ℝ × Coord n) × (ℝ × Coord n) =>
      β q.1.2 - q.1.1^2) (y,d) :=
    (hβ.comp (f := fun q : (ℝ × Coord n) × (ℝ × Coord n) => q.1.2)
      (x := (y,d)) continuousAt_fst.snd).sub (continuousAt_fst.fst.pow 2)
  have hL : ContinuousAt (fun _ : (ℝ × Coord n) × (ℝ × Coord n) => L) (y,d) :=
    continuousAt_const
  exact (hL.mul (Real.continuous_exp.continuousAt.comp he)).mul
    (hm.sqrt.rpow_const (Or.inr hp.le))

theorem exp_stripExponent (hΩ : Kahler Ω) (c : Patch n Y)
    (β : Coord n → ℝ) (p : ℝ) {L : ℝ} (hL : 0 < L)
    {y d : ℝ × Coord n} (hy : y.2 ∈ c.dom) (hd : d ≠ 0) :
    Real.exp (stripExponent Ω c β p L y d) = stripFactor Ω c β p L y d := by
  have hm : 0 < stripMetric Ω c y.2 d.1 d.2 := stripMetric_pos hΩ c hy hd
  rw [stripExponent,stripFactor,Real.rpow_def_of_pos (Real.sqrt_pos.2 hm),
    Real.log_sqrt hm.le,add_sub_assoc,Real.exp_add,Real.exp_add,Real.exp_log hL]
  congr 2
  ring

/-- Multiplication by a complex number scales the spatial metric exactly.
In the time coordinate only the real part is retained, decreasing the norm. -/
theorem stripFactor_complex_smul_le (hΩ : Kahler Ω) (c : Patch n Y)
    (β : Coord n → ℝ) {p L : ℝ} (hp : 0 < p) (hL : 0 < L)
    {y d : ℝ × Coord n} (hy : y.2 ∈ c.dom) (hd : d ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    stripFactor Ω c β p L y (a.re * d.1,a • d.2) ≤
      Real.exp (stripExponent Ω c β p L y d + p * Real.log ‖a‖) := by
  have hm : 0 < stripMetric Ω c y.2 d.1 d.2 := stripMetric_pos hΩ c hy hd
  have ht : stripMetric Ω c y.2 (a.re * d.1) (a • d.2) ≤
      ‖a‖^2 * stripMetric Ω c y.2 d.1 d.2 := by
    have he := stripMetric_complex_smul hΩ c hy a d.2
    simp only [stripMetric,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at he
    rw [stripMetric,stripMetric,he,mul_add,mul_pow]
    have hr : a.re^2 ≤ ‖a‖^2 := sub_nonneg.mp ((sq_nonneg a.im).trans_eq (Complex.sq_norm_sub_sq_re a).symm)
    exact add_le_add (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) le_rfl
  rw [Real.exp_add,exp_stripExponent hΩ c β p hL hy hd,stripFactor,stripFactor]
  rw [mul_assoc (L * _)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL.le (Real.exp_pos _).le)
  refine (Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ht) hp.le).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
    Real.mul_rpow (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.rpow_def_of_pos (norm_pos_iff.mpr ha),mul_comm (Real.log ‖a‖),mul_comm]


theorem stripExponent_smooth (hΩ : Kahler Ω) (c : Patch n Y)
    {β : Coord n → ℝ} (hβ : ContDiff ℝ ∞ β) (p L : ℝ)
    {d : ℝ × Coord n} (hd : d ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => stripExponent Ω c β p L x d) (univ ×ˢ c.dom) := by
  intro y hy
  have hg : ContDiffAt ℝ ∞ (fun x : ℝ × Coord n =>
      Real.log (stripMetric Ω c x.2 d.1 d.2)) y :=
    (stripMetric_log_smooth hΩ c hy.2 hd).comp y contDiffAt_snd
  exact (((contDiffAt_const.add (hβ.contDiffAt.comp y contDiffAt_snd)).sub
    (contDiffAt_fst.pow 2)).add (contDiffAt_const.mul hg)).contDiffWithinAt

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
