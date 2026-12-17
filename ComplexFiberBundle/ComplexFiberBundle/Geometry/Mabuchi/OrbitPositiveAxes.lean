import ComplexFiberBundle.Geometry.Mabuchi.OrbitAverageBound

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {ν μ : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure μ]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem jointly_integral (ν : Measure Y) [IsFiniteMeasure ν]
    (u : V → Y → ℝ) (hu : Continuous (Function.uncurry u)) :
    Continuous (fun x => ∫ y, u x y ∂ν) := by
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  simpa only [setIntegral_univ] using continuous_parametric_integral_of_continuous
    (μ := ν) hu (isCompact_univ (X := Y))

def positiveEnergy (ν : Measure Y) (v : V →ₗ[ℝ] Y → ℝ) (x : V) :=
  ∫ y, (max (v x y) 0)^2 ∂ν

omit [IsFiniteMeasure ν] [TopologicalSpace Y] [CompactSpace Y] [OpensMeasurableSpace Y] [FiniteDimensional ℝ V] in
theorem positive_scale (ν : Measure Y) (v : V →ₗ[ℝ] Y → ℝ) (x : V)
    {a : ℝ} (ha : 0 ≤ a) :
    positiveEnergy ν v (a • x) = a^2 * positiveEnergy ν v x := by
  unfold positiveEnergy
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    rw [← mul_pow]
    rcases le_total (v x y) 0 with h|h
    · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha h),mul_zero]
    rw [max_eq_left h,max_eq_left (mul_nonneg ha h)]

omit [FiniteDimensional ℝ V] in
theorem positive_axis [ν.IsOpenPosMeasure] (v : V →ₗ[ℝ] Y → ℝ)
    (hv : ∀ x, Continuous (v x)) (hi : Function.Injective v)
    (hm : ∀ x, (∫ y, v x y ∂ν) = 0) {x : V} (hx : x ≠ 0) :
    0 < positiveEnergy ν v x := by
  have h : ∃ y, 0 < v x y := by
    by_contra! hb
    have he : ∃ y, v x y ≠ 0 := by
      by_contra! he
      exact hx (hi (by rw [map_zero];exact funext he))
    obtain ⟨y,hy⟩ := he
    have hp := integral_pos_of_integrable_nonneg_ne_zero (μ := ν)
      (hv x).neg (compactIntegral (hv x).neg) (fun t => neg_nonneg.mpr (hb t))
      (x := y) (neg_ne_zero.mpr hy)
    change 0 < ∫ t, -v x t ∂ν at hp
    rw [integral_neg,hm,neg_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨y,hy⟩ := h
  have hc : Continuous fun z => (max (v x z) 0)^2 :=
    ((hv x).max continuous_const).pow _
  exact integral_pos_of_integrable_nonneg_ne_zero hc (compactIntegral hc)
    (fun _ => sq_nonneg _) (x := y) (by rw [max_eq_left hy.le]; positivity)

theorem positive_uniform [ν.IsOpenPosMeasure] (v : V →ₗ[ℝ] Y → ℝ)
    (hv : Continuous (Function.uncurry (fun x => v x))) (hi : Function.Injective v)
    (hm : ∀ x, (∫ y, v x y ∂ν) = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖^2 ≤ positiveEnergy ν v x := by
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  have he : Continuous (positiveEnergy ν v) :=
    jointly_integral ν (fun x y => (max (v x y) 0)^2) ((hv.max continuous_const).pow _)
  have hp (x : V) (hx : x ∈ Metric.sphere (0:V) 1) : 0 < positiveEnergy ν v x := by
    apply positive_axis v (fun u => hv.comp (continuous_const.prodMk continuous_id)) hi hm
    rintro rfl
    simp at hx
  obtain ⟨c,hc,hl⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ Metric.sphere (0:V) 1, c ≤ positiveEnergy ν v x := by
    by_cases h : (Metric.sphere (0:V) 1).Nonempty
    · obtain ⟨x,hx,hmn⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn h he.continuousOn
      exact ⟨_,hp x hx,fun _ h' => hmn h'⟩
    exact ⟨1,one_pos,fun _ hx => (h ⟨_,hx⟩).elim⟩
  refine ⟨c,hc,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx,positiveEnergy]
  have hn := norm_pos_iff.mpr hx
  have h := hl (‖x‖⁻¹ • x) (by simp [norm_smul,hn.ne'])
  rw [positive_scale ν v x (inv_nonneg.mpr hn.le),inv_pow,← div_eq_inv_mul] at h
  exact (le_div_iff₀ (by positivity : 0 < ‖x‖^2)).mp h


end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end
