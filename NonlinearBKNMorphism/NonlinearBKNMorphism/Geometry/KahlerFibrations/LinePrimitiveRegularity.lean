import NonlinearBKNMorphism.Geometry.KahlerFibrations.HolomorphicLineFlow
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Interval
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

namespace ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

variable {n : ℕ}

/-- The local increment of a primitive on short line segments already
determines its Fréchet derivative. The path formula needs no advance
regularity of the primitive itself. -/
theorem line_primitive_regular {h : Coord n → ℝ} {β : Coord n → Coord n →L[ℝ] ℝ}
    {U : Set (Coord n)} (hu : IsOpen U) (hβ : ContDiffOn ℝ ∞ β U)
    (hh : ∀ x ∈ U, ∀ᶠ y in 𝓝 x,
      h y - h x = ∫ s in (0:ℝ)..1, β (x + s • (y-x)) (y-x)) :
    ContDiffOn ℝ ∞ h U ∧ ∀ x ∈ U, fderiv ℝ h x = β x := by
  have hd (x) (hx : x ∈ U) : HasFDerivAt h (β x) x := by
    rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε hε
    have hc := hβ.continuousOn.continuousAt (hu.mem_nhds hx)
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (hu.mem_nhds hx) (hc (Metric.ball_mem_nhds (β x) hε)))
    filter_upwards [hh x hx,Metric.ball_mem_nhds x hr] with y hy hyr
    let z : ℝ → Coord n := fun s => x + s • (y-x)
    have hz (s) (h : s ∈ Icc (0:ℝ) 1) :
        z s ∈ U ∧ ‖β (z s) - β x‖ < ε := by
      have hb : z s ∈ Metric.ball x r := by
        unfold z
        rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
          Real.norm_eq_abs,abs_of_nonneg h.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans_lt
          (by rwa [← dist_eq_norm])
      exact ⟨(hs hb).1,by rw [← dist_eq_norm]; exact (hs hb).2⟩
    have hi : IntervalIntegrable (fun s => β (z s) (y-x)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      have cz : Continuous z := by unfold z; fun_prop
      exact (hβ.continuousOn.comp cz.continuousOn (fun s h => (hz s h).1)).clm_apply
        continuousOn_const
    have hb : ‖∫ s in (0:ℝ)..1, β (z s) (y-x) - β x (y-x)‖ ≤ ε * ‖y-x‖ * |1-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s h
      rw [uIoc_of_le zero_le_one] at h
      exact ((β (z s) - β x).le_opNorm (y-x)).trans
        (mul_le_mul_of_nonneg_right (hz s ⟨h.1.le,h.2⟩).2.le (norm_nonneg _))
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,one_smul,abs_one,mul_one] at hb
    rw [hy]
    exact hb
  have he (x) (hx : x ∈ U) : fderiv ℝ h x = β x := (hd x hx).fderiv
  refine ⟨(contDiffOn_infty_iff_fderiv_of_isOpen hu).mpr ⟨?_,hβ.congr he⟩,he⟩
  exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt

end ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
end
