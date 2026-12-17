import ComplexFiberBundle.Geometry.Mabuchi.BBFluxTensor
import ComplexFiberBundle.Geometry.Mabuchi.BBFluxProduct

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open OrbitMinimum Delta
namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    [CompactSpace Y] [T2Space Y]
    {Ω : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}
    {h f g : ℝ → Y → ℝ} {χ : ℝ → ℝ} {η : Y → ℝ}

private theorem integral_weight_bound {A : Forms n Y} {u k : Y → ℝ} {M : ℝ}
    (hΩ : Kahler Ω) (hA : Kahler A) (hu : Continuous u) (hk : Continuous k)
    (hoff : ∀ y, y ∉ tsupport η → k y = 0)
    (hm : ∀ y, |k y| * volumeRatio Ω A y ≤ M) :
    |∫ y, u y * k y ∂volumeOf A| ≤ M * ∫ y in tsupport η, |u y| ∂volumeOf Ω := by
  let _ := Orbit.volume_finite hΩ
  let s := tsupport η
  let F (y : Y) := volumeRatio Ω A y * (u y * k y)
  have he : (∫ y in s, F y ∂volumeOf Ω) = (∫ y, u y * k y ∂volumeOf A) := by
    rw [(volumeRatio_volumeOf hΩ hA).2.2.2 (fun y => u y * k y) (hu.mul hk)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [F,hoff y hy]
  have hc : Continuous F := (volumeRatio_volumeOf hΩ hA).1.1.mul (hu.mul hk)
  have hi : Integrable (fun y => |F y|) ((volumeOf Ω).restrict s) :=
    hc.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun y => M * |u y|) ((volumeOf Ω).restrict s) :=
    (continuous_const.mul hu.abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← he,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono hi hj ?_)
  intro y
  change |volumeRatio Ω A y * (u y * k y)| ≤ M * |u y|
  rw [abs_mul,abs_mul,abs_of_pos ((volumeRatio_volumeOf hΩ hA).2.1 y)]
  calc
    _ = (|k y| * volumeRatio Ω A y) * |u y| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hm y) (abs_nonneg _)

/-- Estimate the interior term and the two endpoint terms on exactly the
closed support of the spatial test. -/
theorem flux_weight_bound {M : ℝ} (hp : PotentialPath Ω ρ U)
    (hη : SmoothPotential (n := n) η) (hχ : TimeTest χ)
    (hm : ∀ t, t ∈ Icc (0:ℝ) 1 → ∀ y,
      |L ρ U (tensorTest χ η) t y| * volumeRatio Ω (ρ t) y ≤ M ∧
      |deriv χ t * η y| * volumeRatio Ω (ρ t) y ≤ M)
    (hh : Continuous (Function.uncurry h)) :
    |flux ρ U χ η h| ≤ M * ∫ p : ℝ × Y, |h p.1 p.2| ∂(volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod
        ((volumeOf Ω).restrict (tsupport η)) := by
  let _ := Orbit.volume_finite hp.base
  let ℒ := L ρ U (tensorTest χ η)
  let J (t : ℝ) := ∫ y in tsupport η, |h t y| ∂volumeOf Ω
  let I (t : ℝ) := ∫ y, h t y * ℒ t y ∂volumeOf (ρ t)
  have hL : Continuous (Function.uncurry ℒ) :=
    continuous_joint (smooth_L hp (smooth_tensor hχ.smooth hη))
  have hc : Continuous J := continuous_parametric_integral_of_continuous
    (μ := volumeOf Ω) (f := fun t y => |h t y|) hh.abs (isClosed_tsupport η).isCompact
  have hi : Continuous I := path_integral_continuous (h := fun t y => h t y * ℒ t y)
    hp (hh.mul hL)
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |I t| ≤ M * J t :=
    integral_weight_bound (η := η) hp.base (hp.positive t)
      (slice_continuous (h := h) hh t) (slice_continuous (h := ℒ) hL t)
      (tensor_zero_off hp hη hχ t) (fun y => (hm t ht y).1)
  have ht : |∫ t in (0:ℝ)..1, I t| ≤ M * (∫ t in (0:ℝ)..1, J t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      (intervalIntegral.integral_mono_on zero_le_one (hi.abs.intervalIntegrable _ _)
        ((continuous_const.mul hc).intervalIntegrable _ _) hb)
  have he (t : ℝ) (ht' : t ∈ Icc (0:ℝ) 1) :
      |deriv χ t * (∫ y, h t y * η y ∂volumeOf (ρ t))| ≤ M * J t := by
    have heq : deriv χ t * (∫ y, h t y * η y ∂volumeOf (ρ t)) =
        ∫ y, h t y * (deriv χ t * η y) ∂volumeOf (ρ t) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
    rw [heq]
    exact integral_weight_bound (η := η) hp.base (hp.positive t)
      (slice_continuous (h := h) hh t) (continuous_const.mul hη.1)
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy,mul_zero])
      (fun y => (hm t ht' y).2)
  rw [strip_integral (volumeOf Ω) (isClosed_tsupport η)
    (h := fun p : ℝ × Y => |h p.1 p.2|) hh.abs, mul_add,mul_add]
  unfold flux
  exact (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ht (he 0 ⟨le_rfl,zero_le_one⟩)))
    (he 1 ⟨zero_le_one,le_rfl⟩))

variable {ρj : ℕ → ℝ → Forms n Y} {V : ℕ → ℝ → Y → ℝ}

/-- Uniform L¹ continuity of the tested flux, including both boundary atoms. -/
theorem flux_lipschitz
    (hp : ∀ j, PotentialPath Ω (ρj j) (V j))
    (hη : SmoothPotential (n := n) η) (hχ : TimeTest χ) {K : ℝ}
    (hc : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, 0 ≤ acceleration (ρj j) (V j) t y)
    (ha : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, timePotential (timePotential (V j)) t y ≤ K)
    (hg : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ (p : Patch n Y) x, x ∈ p.dom → ∀ w,
      ρj j t p x w (Complex.I • w) ≤ K * Ω p x w (Complex.I • w)) :
    ∃ M : ℝ, 0 < M ∧ ∀ j (f g : ℝ → Y → ℝ),
      Continuous (Function.uncurry f) → Continuous (Function.uncurry g) →
      |flux (ρj j) (V j) χ η f - flux (ρj j) (V j) χ η g| ≤
        M * ∫ p : ℝ × Y, |f p.1 p.2 - g p.1 p.2| ∂(volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod
        ((volumeOf Ω).restrict (tsupport η)) := by
  obtain ⟨M,hM,hm⟩ := test_weight_bound hp hη hχ hc ha hg
  refine ⟨M,hM,?_⟩
  intro j f g hf hg'
  let h : ℝ → Y → ℝ := fun t y => f t y - g t y
  have hh : Continuous (Function.uncurry h) := hf.sub hg'
  have he : flux (ρj j) (V j) χ η f - flux (ρj j) (V j) χ η g =
      flux (ρj j) (V j) χ η h := by
    have ha' := flux_add (f := h) (g := g) (hp j) hχ hη hh hg'
    simp only [h,sub_add_cancel] at ha'
    exact sub_eq_iff_eq_add.mpr ha'
  rw [he]
  exact flux_weight_bound (hp j) hη hχ (hm j) hh

/-- A uniform error on the spatial support controls the flux, without
any approximation requirement outside that support. -/
theorem flux_uniform
    (hp : ∀ j, PotentialPath Ω (ρj j) (V j))
    (hη : SmoothPotential (n := n) η) (hχ : TimeTest χ) {K : ℝ}
    (hc : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, 0 ≤ acceleration (ρj j) (V j) t y)
    (ha : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ y, timePotential (timePotential (V j)) t y ≤ K)
    (hg : ∀ j t, t ∈ Icc (0:ℝ) 1 → ∀ (p : Patch n Y) x, x ∈ p.dom → ∀ w,
      ρj j t p x w (Complex.I • w) ≤ K * Ω p x w (Complex.I • w)) :
    ∃ M : ℝ, 0 < M ∧ ∀ j (f g : ℝ → Y → ℝ),
      Continuous (Function.uncurry f) → Continuous (Function.uncurry g) →
      ∀ ε : ℝ, 0 ≤ ε → (∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ tsupport η, |f t y - g t y| ≤ ε) →
      |flux (ρj j) (V j) χ η f - flux (ρj j) (V j) χ η g| ≤ M * ε := by
  let _ := Orbit.volume_finite (hp 0).base
  let μ := (volume.restrict (Ioc (0:ℝ) 1) + Measure.dirac 0 + Measure.dirac 1).prod
        ((volumeOf Ω).restrict (tsupport η))
  obtain ⟨M,hM,hm⟩ := flux_lipschitz hp hη hχ hc ha hg
  refine ⟨max (M * μ.real univ) 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro j f g hf hg' ε hε he
  have hi := strip_integral_bound (volumeOf Ω) (isClosed_tsupport η)
    (h := fun p : ℝ × Y => |f p.1 p.2 - g p.1 p.2|) (hf.sub hg').abs he
  refine (hm j f g hf hg').trans ((mul_le_mul_of_nonneg_left hi hM.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hε


end ComplexFiberBundle.Geometry.Mabuchi.BB
end
