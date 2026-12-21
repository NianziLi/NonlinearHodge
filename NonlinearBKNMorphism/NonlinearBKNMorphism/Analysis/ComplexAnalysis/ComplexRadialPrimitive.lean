import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Radial primitives for the local complex ODE -/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology Interval

namespace NonlinearHodge.PaperGeometry.ComplexODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Integrate an equation's right-hand side along the radial segment
from zero to the complex coordinate. -/
def radialPrimitive (f : ℂ → E) (z : ℂ) : E :=
  z • ∫ t : ℝ in (0 : ℝ)..1, f ((t : ℂ) * z)

@[simp] theorem radialPrimitive_zero (f : ℂ → E) : radialPrimitive f 0 = 0 := zero_smul _ _

private theorem radial_mem {R : ℝ} {z : ℂ} (hz : z ∈ ball 0 R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * z ∈ ball 0 R := by
  rw [mem_ball, dist_zero_right] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz

omit [NormedSpace ℂ E] in
private theorem radialContinuous {R : ℝ} {f : ℂ → E}
    (hf : ContinuousOn f (ball 0 R)) {z : ℂ} (hz : z ∈ ball 0 R) :
    ContinuousOn (fun t : ℝ => f ((t : ℂ) * z)) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  exact hf.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
    (fun _ ht => radial_mem hz ht)

variable [CompleteSpace E]

/-- The radial integral of a holomorphic function on a disk is a
primitive there. This is the antiderivative used by complex Picard iteration. -/
theorem hasDerivAt_radialPrimitive {R : ℝ} {f : ℂ → E}
    (hf : ContDiffOn ℂ 1 f (ball 0 R)) {z : ℂ} (hz : z ∈ ball 0 R) :
    HasDerivAt (radialPrimitive f) (f z) z := by
  let I (w : ℂ) := ∫ t : ℝ in (0 : ℝ)..1, f ((t : ℂ) * w)
  let J (w : ℂ) (t : ℝ) := (t : ℂ) • deriv f ((t : ℂ) * w)
  have dcont : ContinuousOn (deriv f) (ball 0 R) :=
    hf.continuousOn_deriv_of_isOpen isOpen_ball le_rfl
  have jcont : ContinuousOn (J z) (uIcc 0 1) :=
    Complex.continuous_ofReal.continuousOn.smul (radialContinuous dcont hz)
  obtain ⟨r, rz, rR⟩ := exists_between (show ‖z‖ < R by simpa [mem_ball, dist_zero_right] using hz)
  have hs : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball rR
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).bddAbove_image (dcont.mono hs).norm
  have inSmall {w : ℂ} (hw : w ∈ ball z (r - ‖z‖)) : ‖w‖ < r := by
    have hdist : ‖w - z‖ < r - ‖z‖ := by simpa [mem_ball, dist_eq_norm] using hw
    have h : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      calc
        ‖w‖ = dist w 0 := (dist_zero_right w).symm
        _ ≤ dist w z + dist z 0 := dist_triangle w z 0
        _ = _ := by rw [dist_eq_norm w z, dist_zero_right]
    linarith
  have intime {t : ℝ} (ht : t ∈ uIoc (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one] at ht
    exact ⟨ht.1.le, ht.2⟩
  have hd : HasDerivAt I (∫ t : ℝ in (0 : ℝ)..1, J z t) z := by
    suffices H : IntervalIntegrable (J z) volume 0 1 ∧
        HasDerivAt I (∫ t : ℝ in (0 : ℝ)..1, J z t) z from H.2
    apply intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w t => f ((t : ℂ) * w)) (bound := fun _ => max 0 M) (F' := J)
      (ball_mem_nhds z (sub_pos.mpr rz))
    · filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (radialContinuous hf.continuousOn hw).aestronglyMeasurable measurableSet_uIcc
        |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
    · exact (radialContinuous hf.continuousOn hz).intervalIntegrable
    · exact jcont.aestronglyMeasurable measurableSet_uIcc
        |>.mono_measure (Measure.restrict_mono uIoc_subset_uIcc le_rfl)
    · filter_upwards with t ht w hw
      have H := intime ht
      have hnorm : ‖(t : ℂ) * w‖ ≤ r := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg H.1]
        exact (mul_le_of_le_one_left (norm_nonneg w) H.2).trans (inSmall hw).le
      have Hderiv : ‖deriv f ((t : ℂ) * w)‖ ≤ M :=
        hM (mem_image_of_mem _ (by simpa [mem_closedBall, dist_zero_right] using hnorm))
      change ‖(t : ℂ) • deriv f ((t : ℂ) * w)‖ ≤ max 0 M
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg H.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) H.2).trans (Hderiv.trans (le_max_right _ _))
    · exact intervalIntegrable_const
    · filter_upwards with t ht w hw
      have hmem : w ∈ ball (0 : ℂ) R := by
        simpa [mem_ball, dist_zero_right] using (inSmall hw).trans rR
      have d := (hf.differentiableOn (by decide) _ (radial_mem hmem (intime ht))).differentiableAt
        (isOpen_ball.mem_nhds (radial_mem hmem (intime ht)))
      have hc : HasDerivAt (fun x : ℂ => (t : ℂ) * x) (t : ℂ) w := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id w).const_mul (t : ℂ)
      exact d.hasDerivAt.scomp w hc
  have vertical : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t • f ((t : ℂ) * z))
        (f ((t : ℂ) * z) + z • J z t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have H := radial_mem hz ht
    have d := (hf.differentiableOn (by decide) _ H).differentiableAt (isOpen_ball.mem_nhds H)
    have hc : HasDerivAt (fun w : ℂ => w * z) z (t : ℂ) := hasDerivAt_mul_const z
    have d0 : HasDerivAt (fun w : ℂ => f (w * z)) (z • deriv f ((t : ℂ) * z)) (t : ℂ) :=
      HasDerivAt.scomp (t : ℂ) d.hasDerivAt hc
    have d' : HasDerivAt (fun u : ℝ => f ((u : ℂ) * z)) (z • deriv f ((t : ℂ) * z)) t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using!
        HasDerivAt.scomp t d0 Complex.ofRealCLM.hasDerivAt
    have h := (hasDerivAt_id t).smul d'
    have comm : t • (z • deriv f ((t : ℂ) * z)) = z • J z t := by
      show t • (z • deriv f ((t : ℂ) * z)) = z • ((t : ℂ) • deriv f ((t : ℂ) * z))
      rw [smul_comm t z, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    simpa only [id_eq, one_smul, comm, add_comm] using! h
  have jmul : IntervalIntegrable (fun t => z • J z t) volume 0 1 :=
    (continuousOn_const.smul jcont).intervalIntegrable
  have integrable :
      IntervalIntegrable (fun t : ℝ => f ((t : ℂ) * z) + z • J z t) volume 0 1 :=
    (radialContinuous hf.continuousOn hz).intervalIntegrable.add jmul
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt vertical integrable
  rw [intervalIntegral.integral_add (radialContinuous hf.continuousOn hz).intervalIntegrable
    jmul, intervalIntegral.integral_smul] at eq
  have hI : I z + z • (∫ t : ℝ in (0 : ℝ)..1, J z t) = f z := by
    simpa only [I, Complex.ofReal_one, one_mul, one_smul, zero_smul, sub_zero] using eq
  have result := (hasDerivAt_id z).smul hd
  have h : HasDerivAt (radialPrimitive f) (I z + z • (∫ t : ℝ in (0 : ℝ)..1, J z t)) z := by
    simpa [radialPrimitive, I, add_comm] using! result
  rwa [hI] at h

omit [CompleteSpace E] in
/-- A uniform bound on the integrand gives the factor `‖z‖` in the
radial integral estimate. -/
theorem norm_radialPrimitive_le {R M : ℝ} {f : ℂ → E}
    (hM : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖radialPrimitive f z‖ ≤ ‖z‖ * M := by
  rw [radialPrimitive, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
  have h : ∀ t ∈ uIoc (0 : ℝ) 1, ‖f ((t : ℂ) * z)‖ ≤ M := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact hM _ (radial_mem hz ⟨ht.1.le, ht.2⟩)
  simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const h

omit [CompleteSpace E] in
/-- Subtracting two radial integrals agrees with integrating the
difference of the two continuous integrands. -/
theorem radialPrimitive_sub {R : ℝ} {f g : ℂ → E}
    (hf : ContinuousOn f (ball 0 R)) (hg : ContinuousOn g (ball 0 R))
    {z : ℂ} (hz : z ∈ ball 0 R) :
    radialPrimitive (fun w => f w - g w) z = radialPrimitive f z - radialPrimitive g z := by
  unfold radialPrimitive
  rw [intervalIntegral.integral_sub (radialContinuous hf hz).intervalIntegrable
    (radialContinuous hg hz).intervalIntegrable, smul_sub]

end NonlinearHodge.PaperGeometry.ComplexODE
