import ComplexFiberBundle.Geometry.Mabuchi.DeltaIntegral
import ComplexFiberBundle.Geometry.Mabuchi.DeltaLaplacian
import ComplexFiberBundle.Geometry.Mabuchi.DeltaEndpointSpeed
import ComplexFiberBundle.Geometry.Mabuchi.MabuchiEntropy

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open OrbitMinimum Aubin KEnergy

namespace ComplexFiberBundle.Geometry.Mabuchi.Delta

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω P : Forms n Y} {ρ : ℝ → Forms n Y} {U : ℝ → Y → ℝ}

/-- Entropy with the logarithmic density cut off from below. -/
def cutEntropy (Ω : Forms n Y) (ρ : ℝ → Forms n Y) (U : ℝ → Y → ℝ) (A C t : ℝ) : ℝ :=
  ∫ y, max (Real.log (volumeRatio Ω (ρ t) y)) (-A - C * U t y) ∂volumeOf (ρ t)

/-- The affine support to relative entropy at the fixed metric P. -/
def entropySupport (Ω P : Forms n Y) (ρ : ℝ → Forms n Y) (t : ℝ) : ℝ :=
  (∫ y, entropySlope Ω P y ∂volumeOf (ρ t)) - (volumeOf P).real univ

private theorem support_scalar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (z : ℝ) :
    y * (Real.log x + 1) - x ≤ y * max (Real.log y) z := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hl
  have he := mul_le_mul_of_nonneg_left hl hy.le
  rw [mul_sub y (x / y),mul_div_cancel₀ _ hy.ne'] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) hy.le)
  linarith only [he]

theorem entropySupport_le (hΩ : Kahler Ω) (hP : Kahler P)
    (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t)) (A C t : ℝ) :
    entropySupport Ω P ρ t ≤ cutEntropy Ω ρ U A C t := by
  let _ := Orbit.volume_finite hΩ
  let _ := Orbit.volume_finite hP
  obtain ⟨hp,hx,_,ep⟩ := volumeRatio_volumeOf hΩ hP
  obtain ⟨hr,hy,_,er⟩ := volumeRatio_volumeOf hΩ (hρ t)
  have h := (entropySlope_smooth hΩ hP).1
  have hm : Continuous (fun y =>
      max (Real.log (volumeRatio Ω (ρ t) y)) (-A - C * U t y)) :=
    (hr.1.log fun y => (hy y).ne').max
      (continuous_const.sub (continuous_const.mul (smoothSlice hU (t:=t) univ_mem).1))
  have e : (volumeOf P).real univ = ∫ y, volumeRatio Ω P y ∂volumeOf Ω := by
    simpa only [integral_const,smul_eq_mul,mul_one] using ep (fun _ => (1:ℝ)) continuous_const
  unfold entropySupport cutEntropy
  rw [er _ h,e,er _ hm]
  have hi {g : Y → ℝ} (hc : Continuous g) : Integrable g (volumeOf Ω) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun y => volumeRatio Ω (ρ t) y * entropySlope Ω P y) (volumeOf Ω) :=
    hi (hr.1.mul h)
  rw [← integral_sub hi' (hi hp.1)]
  exact integral_mono ((hi (hr.1.mul h)).sub (hi hp.1)) (hi (hr.1.mul hm))
    (fun y => support_scalar (hx y) (hy y) _)

theorem smooth_entropySupport (hΩ : Kahler Ω) (hP : Kahler P)
    (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ) :
    ContDiff ℝ ∞ (entropySupport Ω P ρ) := by
  have hs := entropySlope_smooth hΩ hP
  have hh := pairing_smooth hΩ hρ hr (along_const hs)
  have h : ContDiff ℝ ∞ (fun t => Pairing Ω (ρ t) (entropySlope Ω P) 1) :=
    hh.comp (f := fun t : ℝ => (t, (1:ℝ))) (contDiff_id.prodMk contDiff_const)
  have he (t : ℝ) : entropySupport Ω P ρ t =
      Pairing Ω (ρ t) (entropySlope Ω P) 1 - (volumeOf P).real univ := by
    rw [pairing_eq hΩ (hρ t) hs (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩),
      blend_one]
    rfl
  rw [funext he]
  exact h.sub (contDiff_const (c := (volumeOf P).real univ))

theorem entropySupport_deriv (hΩ : Kahler Ω) (hP : Kahler P)
    (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (he : ∀ t (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ρ t c z a b = Ω c z a b + ddc (U t) c z a b) (t : ℝ) :
    HasDerivAt (entropySupport Ω P ρ)
      (∫ y, timePotential U t y * lap (ρ t) (fun z => Real.log (volumeRatio Ω P z)) y
        ∂volumeOf (ρ t)) t := by
  let f := fun y => Real.log (volumeRatio Ω P y)
  obtain ⟨hs,hp,_⟩ := volumeRatio_volumeOf hΩ hP
  have hf : SmoothPotential (n := n) f :=
    ⟨hs.1.log (fun y => (hp y).ne'),fun c =>
      (hs.2 c).log (fun z _ => (hp (c.param z)).ne')⟩
  have hv := smoothTime hU (t:=t) univ_mem
  have hd := integral_deriv hΩ hU hρ hr he (along_const (entropySlope_smooth hΩ hP)) t
  apply (hd.sub_const ((volumeOf P).real univ)).congr_deriv
  rw [lap_green (hρ t) hf hv]
  apply integral_congr_ae
  filter_upwards with y
  have hg : gradientAction (ρ t) (timePotential U t) (entropySlope Ω P) y =
      gradientAction (ρ t) (timePotential U t) f y := by
    obtain ⟨c,z,hz,rfl⟩ := patchCover (n := n) y
    rw [gradient_chart (hρ t) hv (entropySlope_smooth hΩ hP) c hz,
      gradient_chart (hρ t) hv hf c hz]
    change fderiv ℝ (fun z => (f ∘ c.param) z + 1) z _ = _
    rw [fderiv_add_const]
  change deriv (fun _ : ℝ => entropySlope Ω P y) t -
    1/2 * gradientAction (ρ t) (timePotential U t) (entropySlope Ω P) y = _
  rw [hg,deriv_const',zero_sub,neg_mul]

theorem continuous_cutEntropy (hΩ : Kahler Ω)
    (hU : SmoothAlong (n := n) univ U) (hρ : ∀ t, Kahler (ρ t)) (hr : Regular ρ)
    (A C : ℝ) : Continuous (cutEntropy Ω ρ U A C) := by
  let _ := Orbit.volume_finite hΩ
  let r := fun t => volumeRatio Ω (ρ t)
  have hs : SmoothAlong (n:=n) univ r :=
    smooth_ratio hΩ (F := ρ) hr (fun t => (hρ t).2)
  have hc := alongContinuous hs
  have hU' := alongContinuous hU
  let g := fun t y => max (Real.log (r t y)) (-A - C * U t y)
  have hg : Continuous (Function.uncurry g) :=
    (hc.log (fun p => ((volumeRatio_volumeOf hΩ (hρ p.1)).2.1 p.2).ne')).max
      (continuous_const.sub (continuous_const.mul hU'))
  have h : Continuous (fun t => ∫ y in univ, r t y * g t y ∂volumeOf Ω) :=
    continuous_parametric_integral_of_continuous (f := fun t y => r t y * g t y)
      (hc.mul hg) isCompact_univ
  have he (t : ℝ) : cutEntropy Ω ρ U A C t =
      ∫ y in univ, r t y * g t y ∂volumeOf Ω := by
    rw [setIntegral_univ]
    have hgt : Continuous (g t) :=
      ((volumeRatio_volumeOf hΩ (hρ t)).1.1.log
        fun y => ((volumeRatio_volumeOf hΩ (hρ t)).2.1 y).ne').max
          (continuous_const.sub (continuous_const.mul (smoothSlice hU (t:=t) univ_mem).1))
    exact (volumeRatio_volumeOf hΩ (hρ t)).2.2.2 (g t) hgt
  rwa [funext he]

/- Continuous dependence of an integral on continuous data on compact Y. -/
omit [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [T2Space Y] in
private theorem integral_joint {X : Type} [TopologicalSpace X] (μ : Measure Y)
    [IsFiniteMeasure μ] (g : X → Y → ℝ) (hg : Continuous (Function.uncurry g)) :
    Continuous (fun x => ∫ y, g x y ∂μ) := by
  let H : C(X,C(Y,ℝ)) := (⟨Function.uncurry g,hg⟩ : C(X × Y,ℝ)).curry
  have h : Continuous (fun f : C(Y,ℝ) => ∫ y, f y ∂μ) := by
    have hi (f : C(Y,ℝ)) : Integrable (fun y => f y) μ :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply LipschitzWith.continuous (K := ⟨μ.real univ,measureReal_nonneg⟩)
    apply LipschitzWith.of_dist_le_mul
    intro f g
    simp only [dist_eq_norm,← integral_sub (hi f) (hi g)]
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun y => (f-g).norm_coe_le_norm y)
  exact h.comp H.continuous

private def integrand (A C : ℝ) (d u : ℝ) : ℝ :=
  max (d * Real.log d) (d * (-A - C * u))

private theorem cut_eq (hΩ : Kahler Ω)
    {t : ℝ} (hρ : Kahler (ρ t)) (hu : Continuous (U t)) (A C : ℝ) :
    cutEntropy Ω ρ U A C t =
      ∫ y, integrand A C (volumeRatio Ω (ρ t) y) (U t y) ∂volumeOf Ω := by
  obtain ⟨hr,hp,_,he⟩ := volumeRatio_volumeOf hΩ hρ
  have hm : Continuous (fun y =>
      max (Real.log (volumeRatio Ω (ρ t) y)) (-A - C * U t y)) :=
    (hr.1.log fun y => (hp y).ne').max (continuous_const.sub (continuous_const.mul hu))
  unfold cutEntropy
  rw [he _ hm]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_max_of_nonneg _ _ (hp y).le)

variable {ρj : ℕ → ℝ → Forms n Y} {Uj : ℕ → ℝ → Y → ℝ}
    {p : Y → ℝ} {t A C : ℝ}

/-- At a fixed time with uniform convergence of the potentials and densities
the cutoff may meet the logarithmic density of the limiting metric. -/
theorem tendsto_cutEntropy (hΩ : Kahler Ω) (hP : Kahler P)
    (hρ : ∀ j, Kahler (ρj j t)) (hU : ∀ j, Continuous (Uj j t))
    (hu : TendstoUniformly (fun j => Uj j t) p atTop)
    (hd : TendstoUniformly (fun j => volumeRatio Ω (ρj j t)) (volumeRatio Ω P) atTop)
    (ha : ∀ y, -A - C * p y ≤ Real.log (volumeRatio Ω P y)) :
    Tendsto (fun j => cutEntropy Ω (ρj j) (Uj j) A C t) atTop (𝓝 (entropy Ω P)) := by
  let _ := Orbit.volume_finite hΩ
  obtain ⟨hs,hpos,_,he⟩ := volumeRatio_volumeOf hΩ hP
  let d : ℕ → C(Y,ℝ) := fun j =>
    ⟨volumeRatio Ω (ρj j t),(volumeRatio_volumeOf hΩ (hρ j)).1.1⟩
  let u : ℕ → C(Y,ℝ) := fun j => ⟨Uj j t,hU j⟩
  let d' : C(Y,ℝ) := ⟨volumeRatio Ω P,hs.1⟩
  let u' : C(Y,ℝ) := ⟨p,hu.continuous (Eventually.of_forall hU).frequently⟩
  have hd' : Tendsto d atTop (𝓝 d') := ContinuousMap.tendsto_iff_tendstoUniformly.mpr hd
  have hu' : Tendsto u atTop (𝓝 u') := ContinuousMap.tendsto_iff_tendstoUniformly.mpr hu
  let g (w : C(Y,ℝ) × C(Y,ℝ)) (y : Y) := integrand A C (w.1 y) (w.2 y)
  have hg : Continuous (Function.uncurry g) := by
    have h₁ : Continuous (fun z : (C(Y,ℝ) × C(Y,ℝ)) × Y => z.1.1 z.2) :=
      continuous_fst.fst.eval continuous_snd
    have h₂ : Continuous (fun z : (C(Y,ℝ) × C(Y,ℝ)) × Y => z.1.2 z.2) :=
      continuous_fst.snd.eval continuous_snd
    exact (Real.continuous_mul_log.comp h₁).max
      (h₁.mul (continuous_const.sub (continuous_const.mul h₂)))
  have e : entropy Ω P = ∫ y, g (d',u') y ∂volumeOf Ω := by
    unfold entropy
    rw [he _ (hs.1.log fun y => (hpos y).ne')]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact (max_eq_left (mul_le_mul_of_nonneg_left (ha y) (hpos y).le)).symm
  rw [e]
  apply ((integral_joint (volumeOf Ω) g hg).continuousAt.tendsto.comp (hd'.prodMk_nhds hu')).congr
  intro j
  exact (cut_eq (ρ := ρj j) (U := Uj j) hΩ (hρ j) (hU j) A C).symm

theorem tendsto_entropySupport (hΩ : Kahler Ω) (hP : Kahler P)
    (hρ : ∀ j, Kahler (ρj j t))
    (hd : TendstoUniformly (fun j => volumeRatio Ω (ρj j t)) (volumeRatio Ω P) atTop) :
    Tendsto (fun j => entropySupport Ω P (ρj j) t) atTop (𝓝 (entropy Ω P)) := by
  let _ := Orbit.volume_finite hΩ
  let _ := Orbit.volume_finite hP
  obtain ⟨hs,hpos,_,he⟩ := volumeRatio_volumeOf hΩ hP
  let d : ℕ → C(Y,ℝ) := fun j =>
    ⟨volumeRatio Ω (ρj j t),(volumeRatio_volumeOf hΩ (hρ j)).1.1⟩
  let d' : C(Y,ℝ) := ⟨volumeRatio Ω P,hs.1⟩
  have hd' : Tendsto d atTop (𝓝 d') := ContinuousMap.tendsto_iff_tendstoUniformly.mpr hd
  let g (w : C(Y,ℝ)) (y : Y) := w y * entropySlope Ω P y
  have hc := (entropySlope_smooth hΩ hP).1
  have hg : Continuous (Function.uncurry g) :=
    (continuous_fst.eval continuous_snd).mul (hc.comp continuous_snd)
  have e : entropy Ω P = (∫ y, g d' y ∂volumeOf Ω) - (volumeOf P).real univ := by
    change _ = (∫ y, volumeRatio Ω P y * entropySlope Ω P y ∂volumeOf Ω) - _
    rw [← he _ hc]
    have hi := (hs.1.log fun y => (hpos y).ne').integrable_of_hasCompactSupport
      (μ := volumeOf P) (HasCompactSupport.of_compactSpace _)
    unfold entropySlope entropy
    rw [integral_add hi (integrable_const 1),integral_const,smul_eq_mul,mul_one,add_sub_cancel_right]
  rw [e]
  apply (((integral_joint (volumeOf Ω) g hg).continuousAt.tendsto.comp hd').sub_const
    ((volumeOf P).real univ)).congr
  intro j
  exact congrArg (fun a => a - (volumeOf P).real univ)
    ((volumeRatio_volumeOf hΩ (hρ j)).2.2.2 _ hc).symm

end ComplexFiberBundle.Geometry.Mabuchi.Delta
end
