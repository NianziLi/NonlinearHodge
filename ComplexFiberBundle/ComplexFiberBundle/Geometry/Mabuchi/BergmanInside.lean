import ComplexFiberBundle.Geometry.Mabuchi.BergmanRadial
import ComplexFiberBundle.Geometry.Mabuchi.BergmanTrial

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}

/-- The integral over an open disk can be approximated from below by an
integral at a strictly smaller radius. -/
theorem exists_inside_disk {R : ℝ} (hR : 0 < R) {F : Coord n → ℝ} (hF : Continuous F)
    {a : ℝ} (ha : a < ∫ w in disk n R, F w) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ a < ∫ w in disk n r, F w := by
  obtain ⟨u, hm, hu, ht⟩ := exists_seq_strictMono_tendsto' hR
  have hmono : Monotone (fun k => disk n (u k)) := by
    intro i j hij z hz
    exact lt_of_lt_of_le (show radiusSq z < u i ^ 2 from hz)
      (pow_le_pow_left₀ (hu i).1.le (hm.monotone hij) 2)
  have hsets : (⋃ k, disk n (u k)) = disk n R := by
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact lt_of_lt_of_le (show radiusSq z < u k ^ 2 from hk)
        (pow_le_pow_left₀ (hu k).1.le (hu k).2.le 2)
    · intro hz
      exact ((ht.pow 2).eventually (lt_mem_nhds (show radiusSq z < R ^ 2 from hz))).exists
  have hi : IntegrableOn F (⋃ k, disk n (u k)) := by
    rw [hsets]
    exact (hF.continuousOn.integrableOn_compact
      (isBounded_disk n R).isCompact_closure).mono_set subset_closure
  have ht' := tendsto_setIntegral_of_monotone
    (fun k => (isOpen_disk n (u k)).measurableSet) hmono hi
  rw [hsets] at ht'
  obtain ⟨k, hk⟩ := (ht'.eventually (lt_mem_nhds ha)).exists
  exact ⟨u k, (hu k).1, (hu k).2, hk⟩

/-- A strict lower bound on an integral is preserved after multiplication by
a suitably chosen constant strictly less than one. -/
theorem exists_exp_loss {a b : ℝ} (h : a < b) : ∃ ε : ℝ, 0 < ε ∧ a < Real.exp (-ε) * b := by
  have hcont : Continuous (fun ε : ℝ => Real.exp (-ε) * b) := by fun_prop
  have hr : Tendsto (fun ε : ℝ => Real.exp (-ε) * b) (𝓝[>] 0) (𝓝 b) := by
    have hc : ContinuousWithinAt (fun ε : ℝ => Real.exp (-ε) * b) (Ioi 0) 0 := hcont.continuousWithinAt
    simpa using hc.tendsto
  exact (eventually_mem_nhdsWithin.and (hr.eventually (lt_mem_nhds h))).exists

/-- Lower bound on one fixed interior disk with a small loss in the exponent. -/
theorem trial_lower_disk {χ : Coord n → ℝ} {P : Coord n → ℂ} {A ε r : ℝ}
    {H : Coord n → ℝ} (hχ : Continuous χ) (hP : Differentiable ℂ P) (h0 : P 0 = 0)
    (hu : ∃ f, HolUnit χ f) (hH : Continuous H)
    (hi : ∀ α : ℂ, ‖α‖ = 1 → ∀ z, H (α • z) = H z)
    (h : ∀ w ∈ disk n r, -ε + -H w ≤ A + (P w).re - χ w) :
    Real.exp (-ε) * (∫ w in disk n r, Real.exp (-H w)) ≤ Real.exp A * leastMass χ := by
  rw [← integral_const_mul]
  apply trial_lower_bounded hχ hP h0 A (fun w => Real.exp (-ε) * Real.exp (-H w))
    (continuous_const.mul (Real.continuous_exp.comp hH.neg))
    (fun w => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
    (fun α hα w => by rw [hi α hα w]) (disk n r) (isBounded_disk n r)
    (fun α hα => Set.ext fun _ => phase_mem_disk hα) (isOpen_disk n r).measurableSet _ hu
  intro w hw
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (h w hw)

/-- Local uniform convergence on strictly smaller disks gives a lower bound
for the scaled least mass by the full limiting disk integral. -/
theorem inside_lower {R c : ℝ} {P : ℕ → Coord n → ℂ} {H : Coord n → ℝ}
    {χ : ℕ → Coord n → ℝ} (hR : 0 < R) (hP : ∀ N, Differentiable ℂ (P N))
    (h0 : ∀ N, P N 0 = 0) (hH : Continuous H)
    (hi : ∀ α : ℂ, ‖α‖ = 1 → ∀ z, H (α • z) = H z)
    (hχ : ∀ᶠ N in atTop, Continuous (χ N)) (hu : ∀ᶠ N in atTop, ∃ f, HolUnit (χ N) f)
    (h : ∀ r : ℝ, 0 < r → r < R →
      TendstoUniformlyOn (fun (N : ℕ) w => (N : ℝ)^2 * c + (P N w).re - χ N w)
        (fun w => -H w) atTop (disk n r))
    {a : ℝ} (ha : a < ∫ w in disk n R, Real.exp (-H w)) :
    ∀ᶠ (N : ℕ) in atTop, a ≤ Real.exp ((N : ℝ)^2 * c) * leastMass (χ N) := by
  obtain ⟨r, hr, hrR, ha'⟩ :=
    exists_inside_disk (F := fun w => Real.exp (-H w)) hR (Real.continuous_exp.comp hH.neg) ha
  obtain ⟨ε, hε, hε'⟩ := exists_exp_loss ha'
  filter_upwards [hχ, hu, Metric.tendstoUniformlyOn_iff.mp (h r hr hrR) ε hε] with N hc he hN
  refine hε'.le.trans (trial_lower_disk hc (hP N) (h0 N) he hH hi ?_)
  intro w hw
  have hh := hN w hw
  rw [Real.dist_eq] at hh
  linarith [(abs_lt.mp hh).2]

/-- The volume of the fixed test disk and the one-sided error are the only
quantities entering the logarithmic upper bound. -/
def upper_constant (n : ℕ) (C : ℝ) : ℝ := C - Real.log (volume.real (disk n (1 / 2)))

theorem inside_upper {χ : Coord n → ℝ} {P : Coord n → ℂ} {A C : ℝ}
    (hχ : Continuous χ) (hP : Differentiable ℂ P) (h0 : P 0 = 0)
    (hu : ∃ f, HolUnit χ f) (h : ∀ w ∈ disk n (1 / 2), -C ≤ A + (P w).re - χ w) :
    logKernel χ - A ≤ upper_constant n C := by
  have hl := trial_lower_disk (ε := C) (A := A) (r := 1 / 2) (H := fun _ => 0)
    hχ hP h0 hu continuous_const (fun _ _ _ => rfl)
    (fun w hw => by simpa only [neg_zero, add_zero] using h w hw)
  simp only [neg_zero, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one] at hl
  have hv : 0 < volume.real (disk n (1 / 2)) := ENNReal.toReal_pos
    (volume_disk_pos n (show (0 : ℝ) < 1 / 2 by norm_num)).ne' (volume_disk_lt_top _ _).ne
  have hb := mul_pos (Real.exp_pos (-C)) hv
  have hp : 0 < leastMass χ := pos_of_mul_pos_right (hb.trans_le hl) (Real.exp_pos _).le
  have hh := Real.log_le_log hb hl
  rw [Real.log_mul (Real.exp_pos _).ne' hv.ne', Real.log_mul (Real.exp_pos _).ne' hp.ne',
    Real.log_exp, Real.log_exp] at hh
  unfold logKernel upper_constant
  linarith

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
