import ComplexFiberBundle.Geometry.Mabuchi.OrbitPositiveAxes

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

/-- On the zero sublevel, the quadratic lower bound from a nonzero
centered initial velocity competes with only linear variance growth.
All axes belong to a single finite dimensional family. -/
theorem minimum_integral [ν.IsOpenPosMeasure] {d : Y → ℝ} (hd : RelativeDensity ν μ d)
    (hV : μ.real univ = ν.real univ) (hpos : 0 < ν.real univ)
    (v : V →ₗ[ℝ] Y → ℝ) (hv : Continuous (Function.uncurry (fun x => v x)))
    (hi : Function.Injective v) (hm : ∀ x, (∫ y, v x y ∂ν) = 0)
    (u : V → Y → ℝ) (hu : Continuous (Function.uncurry u)) (h₀ : u 0 = 0)
    (hle : ∀ x y, v x y ≤ u x y)
    (hvar : ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      (∫ y, (u x y - (∫ z, u x z ∂ν) / ν.real univ)^2 ∂ν) ≤ B * ‖x‖) :
    ∃ x : V, ∀ z : V, (∫ y, u x y ∂μ) ≤ ∫ y, u z y ∂μ := by
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨C,hC,hbound⟩ := sublevel_bound hd hV hpos
  obtain ⟨c,hc,hlo⟩ := positive_uniform v hv hi hm
  obtain ⟨B,hB,hva⟩ := hvar
  let R := C * B / c
  have hR : 0 ≤ R := by unfold R; positivity
  let F : V → ℝ := fun x => ∫ y, u x y ∂μ
  have hF : Continuous F := jointly_integral μ u hu
  have he : F 0 = 0 := by simp [F,h₀]
  have bound (x : V) (hx : F x ≤ 0) : x ∈ Metric.closedBall (0:V) R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    by_cases hz : x = 0
    · simpa [hz] using hR
    have h : c * ‖x‖^2 ≤ C * (B * ‖x‖) := (hlo x).trans
      ((hbound _ _ (hv.comp (continuous_const.prodMk continuous_id))
        (hu.comp (continuous_const.prodMk continuous_id)) (hle x) hx _).trans
          (mul_le_mul_of_nonneg_left (hva x) hC.le))
    apply (le_div_iff₀ hc).mpr
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    nlinarith only [h]
  have hz : (0:V) ∈ Metric.closedBall (0:V) R := bound 0 he.le
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:V) R).exists_isMinOn ⟨0,hz⟩ hF.continuousOn
  refine ⟨x,fun z => ?_⟩
  rcases le_total (F z) 0 with h|h
  · exact hx (bound z h)
  exact (hx hz).trans (he.le.trans h)

end ComplexFiberBundle.Geometry.Mabuchi.OrbitMinimum
end
