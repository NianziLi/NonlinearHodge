import ComplexFiberBundle.Geometry.Mabuchi.BergmanRadius

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology ComplexConjugate
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

@[simp] theorem radiusSq_zero (n : ℕ) : radiusSq (0 : Coord n) = 0 := by
  simp [radiusSq]

theorem radiusSq_nonneg (z : Coord n) : 0 ≤ radiusSq z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_sq_le_radiusSq (z : Coord n) : ‖z‖ ^ 2 ≤ radiusSq z := by
  apply (Real.le_sqrt (norm_nonneg z) (radiusSq_nonneg z)).mp
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro j
  apply (Real.le_sqrt (norm_nonneg _) (radiusSq_nonneg z)).mpr
  exact Finset.single_le_sum (f := fun i => ‖z i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem radiusSq_le_norm_sq (z : Coord n) : radiusSq z ≤ (n : ℝ) * ‖z‖ ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin n, ‖z‖ ^ 2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z j) _
    _ = _ := by simp

theorem smooth_radiusSq (n : ℕ) : ContDiff ℝ ∞ (radiusSq (n := n)) := by
  unfold radiusSq
  apply ContDiff.sum
  intro i _
  have h : ContDiff ℝ ∞ (fun z : Coord n => z i) := by fun_prop
  have hr := Complex.reCLM.contDiff.comp h
  have hi := Complex.imCLM.contDiff.comp h
  simp only [Complex.sq_norm,Complex.normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

theorem continuous_radiusSq (n : ℕ) : Continuous (radiusSq (n := n)) :=
  (smooth_radiusSq n).continuous

theorem radiusSq_smul (a : ℂ) (z : Coord n) :
    radiusSq (a • z) = ‖a‖ ^ 2 * radiusSq z := by
  simp only [radiusSq,Pi.smul_apply,norm_smul,mul_pow,Finset.mul_sum]

theorem radiusSq_real_smul (a : ℝ) (z : Coord n) :
    radiusSq (a • z) = a ^ 2 * radiusSq z := by
  simp only [radiusSq,Pi.smul_apply,norm_smul,mul_pow,Finset.mul_sum,Real.norm_eq_abs,sq_abs]

theorem radiusSq_phase {a : ℂ} (ha : ‖a‖ = 1) (z : Coord n) :
    radiusSq (a • z) = radiusSq z := by simp [radiusSq_smul,ha]

theorem phase_mem_disk {a : ℂ} (ha : ‖a‖ = 1) {z : Coord n} {r : ℝ} :
    a • z ∈ disk n r ↔ z ∈ disk n r := by simp [disk,radiusSq_phase ha]

theorem isOpen_disk (n : ℕ) (r : ℝ) : IsOpen (disk n r) :=
  isOpen_lt (continuous_radiusSq n) continuous_const

theorem isBounded_disk (n : ℕ) (r : ℝ) : Bornology.IsBounded (disk n r) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨|r|,fun z hz => ?_⟩
  have ht := (norm_sq_le_radiusSq z).trans (le_of_lt (show radiusSq z < r^2 from hz))
  exact (le_abs_self _).trans (sq_le_sq.mp ht)

theorem volume_disk_lt_top (n : ℕ) (r : ℝ) : volume (disk n r) < ⊤ :=
  (isBounded_disk n r).measure_lt_top

theorem volume_disk_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < volume (disk n r) := by
  have h0 : (0 : Coord n) ∈ disk n r := by
    change radiusSq (0 : Coord n) < r^2
    rw [radiusSq_zero]
    positivity
  exact (isOpen_disk n r).measure_pos volume ⟨0,h0⟩

theorem convex_disk (n : ℕ) (r : ℝ) : Convex ℝ (disk n r) := by
  intro x hx y hy a b ha hb hab
  have h (j : Fin n) :
      ‖(a • x + b • y) j‖^2 ≤ a * ‖x j‖^2 + b * ‖y j‖^2 := by
    simp only [Pi.add_apply,Pi.smul_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    have e : a * ‖x j‖^2 + b * ‖y j‖^2 - (a * ‖x j‖ + b * ‖y j‖)^2 =
        a*b*(‖x j‖-‖y j‖)^2 := by
      linear_combination -(a * ‖x j‖^2 + b * ‖y j‖^2)*hab
    exact sub_nonneg.mp (e.symm ▸ (show 0 ≤ a*b*(‖x j‖-‖y j‖)^2 by positivity))
  have hle : radiusSq (a • x + b • y) ≤ a * radiusSq x + b * radiusSq y := by
    simp only [radiusSq,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => h j
  suffices hh : a * radiusSq x + b * radiusSq y < r^2 from hle.trans_lt hh
  change radiusSq x < r^2 at hx
  change radiusSq y < r^2 at hy
  calc
    _ < a * r^2 + b * r^2 := by
      rcases ha.eq_or_lt with he|ht
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le ha)
          (mul_lt_mul_of_pos_left hy (by linarith))
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ht)
          (mul_le_mul_of_nonneg_left hy.le hb)
    _ = _ := by rw [← add_mul,hab,one_mul]

/-- A point on the positive-radius Euclidean sphere is approached radially
from the open ball, so it lies in the null frontier of a convex set. -/
theorem volume_radiusSq_eq_zero (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume {z : Coord n | radiusSq z = r^2} = 0 := by
  apply measure_mono_null _ ((convex_disk n r).addHaar_frontier volume)
  intro z hz
  change radiusSq z = r^2 at hz
  rw [frontier,(isOpen_disk n r).interior_eq]
  refine ⟨?_,not_lt.mpr hz.ge⟩
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝[<] 1) (𝓝 z) := by
    simpa using ((show Continuous (fun t : ℝ => t • z) by fun_prop).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht' ht0
  change t < 1 at ht'
  change 0 < t at ht0
  change radiusSq (t • z) < r^2
  rw [radiusSq_real_smul,hz]
  exact mul_lt_of_lt_one_left (by positivity) (by nlinarith)

theorem monotone_disk_nat (n : ℕ) : Monotone (fun k : ℕ => disk n (k:ℝ)) := by
  intro i j hij z hz
  have hm : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  exact (show radiusSq z < (i:ℝ)^2 from hz).trans_le (pow_le_pow_left₀ (Nat.cast_nonneg i) hm 2)

theorem iUnion_disk_nat (n : ℕ) : (⋃ k : ℕ, disk n (k:ℝ)) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.sqrt (radiusSq z))
  exact mem_iUnion.mpr ⟨k,Real.lt_sq_of_sqrt_lt hk⟩

/-- Gaussian decay with respect to the Euclidean radius is dominated by
Gaussian decay with respect to the ambient norm. -/
theorem integrable_exp_neg_radiusSq (n : ℕ) :
    Integrable (fun z : Coord n => Real.exp (-radiusSq z)) volume := by
  have hc := (continuous_radiusSq n).neg.rexp
  rcases subsingleton_or_nontrivial (Coord n) with h|h
  · let _ : CompactSpace (Coord n) := ⟨Set.finite_univ.isCompact⟩
    exact hc.integrable_of_hasCompactSupport (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport _) (subset_univ _))
  have hg : Integrable (fun z : Coord n => Real.exp (-(‖z‖^2))) volume := by
    apply (integrable_fun_norm_addHaar (volume : Measure (Coord n))
      (f := fun x : ℝ => Real.exp (-(x^2)))).mpr
    let k := Module.finrank ℝ (Coord n) - 1
    simpa only [smul_eq_mul,Real.rpow_natCast,neg_mul,one_mul,k] using
      integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num) (s := (k:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine hg.mono' hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (neg_le_neg (norm_sq_le_radiusSq z))

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
