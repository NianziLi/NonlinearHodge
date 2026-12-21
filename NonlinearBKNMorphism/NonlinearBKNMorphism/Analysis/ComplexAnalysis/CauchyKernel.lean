import NonlinearBKNMorphism.Analysis.ComplexAnalysis.CauchyTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # Local integrability of the scalar Cauchy kernel -/

noncomputable section
open Set MeasureTheory Complex
open scoped ENNReal

namespace NonlinearHodge.PaperGeometry.CauchyTransform

/-- The function has value zero at the origin, which is irrelevant for
integration. -/
def cauchyKernel (z : ℂ) : ℂ := ((Real.pi : ℂ) * z)⁻¹

theorem norm_cauchyKernel_polar (q : ℝ × ℝ) (h : 0 < q.1) :
    q.1 * ‖cauchyKernel (Complex.polarCoord.symm q)‖ = Real.pi⁻¹ := by
  rw [cauchyKernel, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_polarCoord_symm, abs_of_pos h]
  field_simp

theorem integrableOn_ball_cauchyKernel (r : ℝ) :
    IntegrableOn cauchyKernel (Metric.ball (0 : ℂ) r) := by
  rw [← integrable_indicator_iff measurableSet_ball]
  constructor
  · apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ measurableSet_ball
    unfold cauchyKernel
    fun_prop
  · unfold HasFiniteIntegral
    rw [← Complex.lintegral_comp_polarCoord_symm]
    let R : Set (ℝ × ℝ) := Set.Ioo 0 r ×ˢ Set.Ioo (-Real.pi) Real.pi
    have hR : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
    have bound : (∫⁻ q in Complex.polarCoord.target, ENNReal.ofReal q.1 *
          ENNReal.ofReal ‖(Metric.ball (0 : ℂ) r).indicator cauchyKernel (Complex.polarCoord.symm q)‖) ≤
        ∫⁻ q : ℝ × ℝ, R.indicator (fun _ => ENNReal.ofReal Real.pi⁻¹) q := by
      have hP : MeasurableSet Complex.polarCoord.target :=
        measurableSet_Ioi.prod measurableSet_Ioo
      rw [← lintegral_indicator hP]
      apply lintegral_mono
      intro q
      by_cases hq : q ∈ Complex.polarCoord.target
      · rw [Set.indicator_of_mem hq]
        have openR : 0 < q.1 := hq.1
        by_cases hb : Complex.polarCoord.symm q ∈ Metric.ball (0 : ℂ) r
        · have hr : q.1 < r := by
            have h := Metric.mem_ball.mp hb
            rw [dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos openR] at h
            exact h
          rw [Set.indicator_of_mem hb, Set.indicator_of_mem (show q ∈ R from ⟨⟨openR,hr⟩,hq.2⟩),
            ← ENNReal.ofReal_mul openR.le, norm_cauchyKernel_polar q openR]
        · rw [Set.indicator_of_notMem hb]
          simp
      · simp [Set.indicator_of_notMem hq]
    simp only [← ofReal_norm, smul_eq_mul]
    apply lt_of_le_of_lt bound
    rw [lintegral_indicator hR, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt
      (measure_mono (Set.prod_mono (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_uIcc)
        (Set.Ioo_subset_Icc_self.trans Set.Icc_subset_uIcc)))
      ((isCompact_uIcc.prod isCompact_uIcc).measure_lt_top)

theorem locallyIntegrable_cauchyKernel : LocallyIntegrable cauchyKernel volume := by
  rw [locallyIntegrable_iff]
  intro s hs
  obtain ⟨r, hr⟩ := hs.isBounded.subset_ball (0 : ℂ)
  exact (integrableOn_ball_cauchyKernel r).mono_set hr

end NonlinearHodge.PaperGeometry.CauchyTransform
