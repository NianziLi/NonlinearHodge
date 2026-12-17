import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic

noncomputable section
open Complex InnerProductSpace Filter Set Metric Real
open scoped Topology ComplexConjugate Classical
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {f : ℂ → ℝ} {r : ℝ}

/-- The Poisson integral inside the disk, with the prescribed boundary values. -/
def diskExtension (f : ℂ → ℝ) (r : ℝ) (z : ℂ) : ℝ :=
  if z ∈ ball (0 : ℂ) r then circleAverage (poissonKernel 0 z • f) 0 r else f z

theorem diskExtension_boundary {z : ℂ} (hz : z ∈ sphere (0 : ℂ) r) :
    diskExtension f r z = f z := by
  have hn : z ∉ ball (0 : ℂ) r := by simp [mem_ball, mem_sphere.mp hz]
  exact ite_eq_right hn

theorem diskExtension_zero (hr : 0 < r) :
    diskExtension f r 0 = circleAverage f 0 r := by
  rw [diskExtension, ite_eq_left (mem_ball_self hr)]
  apply circleAverage_congr_sphere
  intro z hz
  have he : ‖z‖ = r := by simpa [mem_sphere, abs_of_pos hr] using hz
  change poissonKernel 0 0 z * f z = f z
  simp [poissonKernel, he, hr.ne']

theorem diskExtension_harmonic (hr : 0 < r) (hc : ContinuousOn f (closedBall 0 r)) :
    HarmonicOnNhd (diskExtension f r) (ball 0 r) := by
  intro z hz
  let H : ℂ → ℂ := fun w =>
    circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (f ζ : ℂ)) 0 r
  have hi : CircleIntegrable (fun ζ => (f ζ : ℂ)) 0 r :=
    (Complex.continuous_ofReal.comp_continuousOn (hc.mono sphere_subset_closedBall)).circleIntegrable hr.le
  have hns {y : ℂ} (hy : y ∈ ball (0 : ℂ) r) : y ∉ sphere (0 : ℂ) |r| := by
    rw [abs_of_pos hr, mem_sphere]
    exact (mem_ball.mp hy).ne
  have hH : AnalyticAt ℂ H z :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hi z (hns hz)
  have he : (fun y => (H y).re) =ᶠ[𝓝 z] diskExtension f r := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    have hf : CircleIntegrable f 0 r :=
      (hc.mono sphere_subset_closedBall).circleIntegrable hr.le
    unfold H diskExtension
    rw [ite_eq_left hy, re_circleAverage_herglotzRieszKernel_smul hf (hns hy),
      poissonKernel_eq_re_herglotzRieszKernel]
  exact (harmonicAt_congr_nhds he).mp hH.harmonicAt_re

theorem diskExtension_mono {u v : ℂ → ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (sphere 0 r)) (hv : ContinuousOn v (sphere 0 r))
    (h : ∀ w ∈ sphere (0 : ℂ) r, u w ≤ v w)
    (y : ℂ) (hy : y ∈ closedBall (0 : ℂ) r) :
    diskExtension u r y ≤ diskExtension v r y := by
  by_cases hyy : y ∈ ball (0 : ℂ) r
  · simp only [diskExtension, ite_eq_left hyy]
    have hn : y ∉ sphere (0 : ℂ) |r| := by
      rw [abs_of_pos hr, mem_sphere]
      exact (mem_ball.mp hyy).ne
    have hcont : ContinuousOn (poissonKernel 0 y) (sphere (0 : ℂ) |r|) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      exact Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hn)
    apply circleAverage_mono ((hu.circleIntegrable hr.le).continuousOn_smul hcont)
      ((hv.circleIntegrable hr.le).continuousOn_smul hcont)
    intro w hw
    rw [abs_of_pos hr] at hw
    change poissonKernel 0 y w * u w ≤ poissonKernel 0 y w * v w
    apply mul_le_mul_of_nonneg_left (h w hw)
    have eq : ‖w - 0‖ = r := mem_sphere_iff_norm.mp hw
    have lt : ‖y - 0‖ < r := mem_ball_iff_norm.mp hyy
    rw [poissonKernel_def, eq]
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) lt.le 2)) (sq_nonneg _)
  simp only [diskExtension, ite_eq_right hyy]
  exact h y (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hy) (not_lt.mp (mt mem_ball.mpr hyy))))

theorem diskExtension_eq (hf : HarmonicOnNhd f (closedBall 0 r)) :
    diskExtension f r = f := by
  funext y
  unfold diskExtension
  split
  · exact hf.circleAverage_poissonKernel_smul ‹_›
  · rfl

/-- On the boundary the squared distance to a prescribed point agrees
with an affine harmonic function. -/
theorem diskExtension_barrier (hc : ContinuousOn f (closedBall 0 r)) {x : ℂ}
    (hx : x ∈ sphere (0 : ℂ) r) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℂ → ℝ, HarmonicOnNhd b (closedBall 0 r) ∧ b x = ε ∧
      ∀ w ∈ sphere (0 : ℂ) r, |f w - f x| ≤ b w := by
  have hxx := sphere_subset_closedBall hx
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hc x hxx) ε hε
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (show ContinuousOn (fun w => f w - f x) (closedBall 0 r) from hc.sub continuousOn_const)
  let C := M / δ ^ 2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hxx)
  have hC : 0 ≤ C := div_nonneg hM0 (sq_nonneg _)
  let b : ℂ → ℝ := fun y => ε + C * (2 * r ^ 2 - 2 * (y * conj x).re)
  have hb : HarmonicOnNhd b (closedBall 0 r) := by
    intro y _
    have ha : AnalyticAt ℂ (fun z : ℂ => z * conj x) y :=
      analyticAt_id.mul analyticAt_const
    exact (harmonicAt_const ε).add
      (((harmonicAt_const (2 * r ^ 2)).sub (ha.harmonicAt_re.const_smul (c := 2))).const_smul (c := C))
  have he (w : ℂ) (hw : w ∈ sphere (0 : ℂ) r) : b w = ε + C * dist w x ^ 2 := by
    have ew : ‖w‖ = r := by simpa [mem_sphere] using hw
    have ex : ‖x‖ = r := by simpa [mem_sphere] using hx
    unfold b
    rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, ew, ex]
    ring
  refine ⟨b, hb, by simp [he x hx], ?_⟩
  intro w hw
  rw [he w hw]
  by_cases h : dist w x < δ
  · have a := hd (sphere_subset_closedBall hw) h
    rw [Real.dist_eq] at a
    exact a.le.trans (le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _)))
  have hdw := le_of_not_gt h
  calc
    |f w - f x| ≤ M := by simpa only [Real.norm_eq_abs] using hM w (sphere_subset_closedBall hw)
    _ = C * δ ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hδ.ne')).symm
    _ ≤ C * dist w x ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hdw 2) hC
    _ ≤ ε + C * dist w x ^ 2 := le_add_of_nonneg_left hε.le

theorem diskExtension_continuous (hr : 0 < r) (hc : ContinuousOn f (closedBall 0 r)) :
    ContinuousOn (diskExtension f r) (closedBall 0 r) := by
  intro x hxx
  by_cases h : x ∈ ball (0 : ℂ) r
  · exact (diskExtension_harmonic hr hc x h).1.continuousAt.continuousWithinAt
  have hx : x ∈ sphere (0 : ℂ) r :=
    mem_sphere.mpr (le_antisymm (mem_closedBall.mp hxx) (not_lt.mp (mt mem_ball.mpr h)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b, hb, hbx, hbw⟩ := diskExtension_barrier hc hx (half_pos hε)
  have hlo : HarmonicOnNhd (fun y => f x - b y) (closedBall 0 r) :=
    (harmonicOnNhd_const (f x)).sub hb
  have hhi : HarmonicOnNhd (fun y => f x + b y) (closedBall 0 r) :=
    (harmonicOnNhd_const (f x)).add hb
  have hsmall : ∀ᶠ y in 𝓝[closedBall 0 r] x, b y < ε :=
    (hb.continuousOn x hxx).eventually (gt_mem_nhds (hbx.trans_lt (half_lt_self hε)))
  filter_upwards [self_mem_nhdsWithin, hsmall] with y hy hby
  have hl := diskExtension_mono hr (hlo.continuousOn.mono sphere_subset_closedBall)
    (hc.mono sphere_subset_closedBall) (fun w hw => by
      have a := (abs_le.mp (hbw w hw)).1
      linarith) y hy
  have hu := diskExtension_mono hr (hc.mono sphere_subset_closedBall)
    (hhi.continuousOn.mono sphere_subset_closedBall) (fun w hw => by
      have a := (abs_le.mp (hbw w hw)).2
      linarith) y hy
  rw [diskExtension_eq hlo] at hl
  rw [diskExtension_eq hhi] at hu
  rw [diskExtension_boundary hx, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Continuous solution of the Dirichlet problem on a disk and its value at the center. -/
theorem poisson_extension (hr : 0 < r) (hc : ContinuousOn f (closedBall 0 r)) :
    ∃ P : ℂ → ℝ, ContinuousOn P (closedBall 0 r) ∧ P 0 = Real.circleAverage f 0 r ∧
      (∀ z ∈ sphere 0 r, P z = f z) ∧ (∀ z ∈ ball 0 r, HarmonicAt P z) :=
  ⟨diskExtension f r, diskExtension_continuous hr hc, diskExtension_zero hr,
    fun _ hz => diskExtension_boundary hz, diskExtension_harmonic hr hc⟩

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
