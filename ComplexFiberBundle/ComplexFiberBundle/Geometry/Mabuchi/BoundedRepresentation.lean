import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-!
# Bounded representatives on a finite measure space

Restrict a continuous functional on real L¹ to L² and apply the Hilbert
space representation theorem. Testing the resulting vector on indicators
shows that its absolute value is bounded almost everywhere by the dual
norm. Modify on the exceptional set to obtain a pointwise bounded
measurable function for use in the distributional equation.
-/

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]

private def lowerExponent : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ where
  toFun f := ((Lp.memLp f).mono_exponent one_le_two).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ((Lp.coeFn_add f g).trans ?_)
    exact ((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm
  map_smul' a f := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ((Lp.coeFn_smul a f).trans ?_)
    exact ((Lp.coeFn_smul a _).trans ((MemLp.coeFn_toLp _).const_smul a)).symm

private theorem lowerExponent_bound (f : Lp ℝ 2 μ) :
    ‖lowerExponent μ f‖ ≤ (μ univ ^ ((1:ℝ) / 2)).toReal * ‖f‖ := by
  change ‖MemLp.toLp _ ((Lp.memLp f).mono_exponent one_le_two)‖ ≤ _
  rw [Lp.norm_toLp,Lp.norm_def f,mul_comm,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top (show eLpNorm (⇑f) 2 μ < ∞ from Lp.memLp f).ne
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := 2) one_le_two (Lp.memLp f).aestronglyMeasurable
  norm_num at h
  exact h

def inclusion : Lp ℝ 2 μ →L[ℝ] Lp ℝ 1 μ :=
  (lowerExponent μ).mkContinuous _ (lowerExponent_bound μ)

theorem inclusion_ae (f : Lp ℝ 2 μ) : ⇑(inclusion μ f) =ᵐ[μ] ⇑f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent one_le_two)

private theorem inclusion_indicator {s : Set Y} (hs : MeasurableSet s) (ht : μ s ≠ ∞) :
    inclusion μ (indicatorConstLp 2 hs ht (1 : ℝ)) = indicatorConstLp 1 hs ht (1 : ℝ) :=
  Lp.ext (((inclusion_ae μ _).trans indicatorConstLp_coeFn).trans
    indicatorConstLp_coeFn.symm)

variable (F : Lp ℝ 1 μ →L[ℝ] ℝ)

private def representingVector : Lp ℝ 2 μ :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm (F.comp (inclusion μ))

private theorem set_bound (s : Set Y) (hs : MeasurableSet s) (ht : μ s < ∞) :
    |∫ y in s, representingVector μ F y ∂μ| ≤ μ.real s * ‖F‖ := by
  rw [← L2.inner_indicatorConstLp_one hs ht.ne,real_inner_comm,representingVector,
    InnerProductSpace.toDual_symm_apply,ContinuousLinearMap.comp_apply,
    inclusion_indicator,← Real.norm_eq_abs]
  refine (F.le_opNorm _).trans ?_
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [mul_comm]

private theorem ae_bound : ∀ᵐ y ∂μ, |representingVector μ F y| ≤ ‖F‖ := by
  have hu := (Lp.memLp (representingVector μ F)).integrable one_le_two
  have hp : ⇑(representingVector μ F) ≤ᵐ[μ] fun _ => ‖F‖ := by
    apply ae_le_of_forall_setIntegral_le hu (integrable_const _)
    intro s hs ht
    rw [setIntegral_const,smul_eq_mul]
    exact (abs_le.mp (set_bound μ F s hs ht)).2
  have hn : (fun _ => -‖F‖) ≤ᵐ[μ] ⇑(representingVector μ F) := by
    apply ae_le_of_forall_setIntegral_le (integrable_const _) hu
    intro s hs ht
    rw [setIntegral_const,smul_eq_mul,mul_neg]
    exact (abs_le.mp (set_bound μ F s hs ht)).1
  filter_upwards [hp,hn] with y hy hy' using abs_le.mpr ⟨hy',hy⟩

theorem bounded_representative :
    ∃ u : Y → ℝ, Measurable u ∧ (∀ y, |u y| ≤ ‖F‖) ∧
      ∀ (f : Y → ℝ) (hf : MemLp f 2 μ),
        F ((hf.integrable one_le_two).toL1 f) = ∫ y, u y * f y ∂μ := by
  let v := representingVector μ F
  let U := {y | |v y| ≤ ‖F‖}
  let u := U.indicator (fun y => v y)
  have hU : MeasurableSet U := measurableSet_le (continuous_abs.measurable.comp (Lp.stronglyMeasurable v).measurable)
    measurable_const
  have he : u =ᵐ[μ] ⇑v := by
    filter_upwards [ae_bound μ F] with y hy
    exact Set.indicator_of_mem (show y ∈ U from hy) _
  refine ⟨u,(Lp.stronglyMeasurable v).measurable.indicator hU,?_,?_⟩
  · intro y
    by_cases hy : y ∈ U
    · rw [show u y = v y from Set.indicator_of_mem hy _]
      exact hy
    rw [show u y = 0 from Set.indicator_of_notMem hy _,abs_zero]
    exact norm_nonneg _
  intro f hf
  have e : (hf.integrable one_le_two).toL1 f = inclusion μ (hf.toLp f) :=
    Lp.ext ((hf.integrable one_le_two).coeFn_toL1.trans
      ((inclusion_ae μ _).trans hf.coeFn_toLp).symm)
  rw [e,show F (inclusion μ (hf.toLp f)) = inner ℝ v (hf.toLp f) from
      (InnerProductSpace.toDual_symm_apply (x := hf.toLp f) (y := F.comp (inclusion μ))).symm,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,hf.coeFn_toLp] with y hy hf'
  rw [hy,hf']
  simp [mul_comm]

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK.LocalLich
end
