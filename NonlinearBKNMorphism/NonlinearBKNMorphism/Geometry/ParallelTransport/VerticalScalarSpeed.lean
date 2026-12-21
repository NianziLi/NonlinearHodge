import NonlinearBKNMorphism.Geometry.ParallelTransport.VerticalScalarGrowth
noncomputable section
open Filter
open scoped Topology
namespace NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
set_option maxHeartbeats 2400000

namespace Scale

def fast (t : ℝ) : ℕ → ℝ
  | 0 => t
  | i+1 => fast t i * Real.sqrt (fast t i)

theorem choose_scale {u : ℕ → ℝ} (hu : Geometric u) :
    ∃ h : ℕ → ℝ, (∀ i, 0 < h i) ∧ (∀ i, h i ≤ 1) ∧ Summable h ∧
    (∀ i, h (i+1) = h i * Real.sqrt (h i)) ∧ ∀ i, h i * u i ≤ 1 := by
  obtain ⟨_,A,B,ha,hb,hu⟩ := hu
  let R := max (2:ℝ) B
  have hr : 2 ≤ R := le_max_left _ _
  have hr' : 0 < R := by linarith
  have hA : 0 < A := by linarith
  let h := fast (1 / (A * R^2))
  have hh (i) : h (i+1) = h i * Real.sqrt (h i) := rfl
  have pos (i) : 0 < h i := by
    induction i with
    | zero => change 0 < 1 / (A * R^2); positivity
    | succ i ih => rw [hh]; positivity
  have hsmall (i) : h i ≤ (1/R)^2 := by
    induction i with
    | zero =>
      change 1 / (A * R^2) ≤ _
      rw [div_pow,one_pow]
      exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) ha)
    | succ i ih =>
      have hi : Real.sqrt (h i) ≤ 1 / R := Real.sqrt_le_iff.mpr ⟨by positivity,ih⟩
      rw [hh]
      exact (mul_le_of_le_one_right (pos i).le
        (hi.trans ((div_le_one hr').mpr (by linarith)))).trans ih
  have hs (i) : Real.sqrt (h i) ≤ 1/R :=
    Real.sqrt_le_iff.mpr ⟨by positivity,hsmall i⟩
  have H (i) : h i * (A * R^i) ≤ 1 := by
    induction i with
    | zero =>
      change 1 / (A * R^2) * (A * R^0) ≤ _
      rw [pow_zero,mul_one,div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
      exact le_mul_of_one_le_right hA.le (one_le_pow₀ (by linarith))
    | succ i ih =>
      rw [hh,pow_succ]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs i) (pos i).le)
        (by positivity : 0 ≤ A * (R^i * R))).trans ?_
      convert ih using 1
      field_simp
  refine ⟨h,pos,fun i => (hsmall i).trans
    (pow_le_one₀ (by positivity) ((div_le_one hr').mpr (by linarith))),?_,hh,?_⟩
  · apply summable_of_ratio_norm_eventually_le (r := 1/R) ((div_lt_one hr').mpr (by linarith))
    exact Eventually.of_forall fun i => by
      rw [Real.norm_of_nonneg (pos _).le, Real.norm_of_nonneg (pos _).le,hh,mul_comm]
      exact mul_le_mul_of_nonneg_right (hs i) (pos i).le
  · intro i
    refine le_trans ?_ (H i)
    exact mul_le_mul_of_nonneg_left ((hu i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _) hA.le)) (pos i).le

theorem eventual_scale {u h : ℕ → ℝ} (hu : Geometric u) (hp : ∀ i, 0 < h i)
    (hs : Summable h) (he : ∀ i, h (i+1) = h i * Real.sqrt (h i)) :
    ∀ᶠ i in atTop, h i * u i ≤ 1 := by
  obtain ⟨_,A,B,ha,hb,hu⟩ := hu
  have ha' : 0 < A := by linarith
  have hb' : 0 < B := by linarith
  have hh : Tendsto (fun i => Real.sqrt (h i) * B) atTop (𝓝 0) := by
    simpa using (hs.tendsto_atTop_zero.sqrt.mul_const B)
  have hf : Summable (fun i => h i * (A * B^i)) := by
    apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
    filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
    have h₀ := hp i
    have h₁ := hp (i+1)
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),he,pow_succ]
    calc
      _ = Real.sqrt (h i) * B * (h i * (A * B^i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hi.le (by positivity)
  filter_upwards [hf.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with i hi
  exact (mul_le_mul_of_nonneg_left (hu i) (hp i).le).trans hi.le

end Scale

end NzLean.HolomorphicConnections.RealBundleTransport.Beltrami
