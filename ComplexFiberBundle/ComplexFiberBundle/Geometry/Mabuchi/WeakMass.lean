import ComplexFiberBundle.Geometry.Mabuchi.RoofPartition
import ComplexFiberBundle.Geometry.Mabuchi.RoofTestVariation
import ComplexFiberBundle.Geometry.Mabuchi.AxisOrbitPotential
import ComplexFiberBundle.Geometry.Mabuchi.PotentialVolume

noncomputable section
open Filter Set MeasureTheory Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives (kahlerVolume)
open NonlinearHodge.PaperGeometry.Submersion
open Orbit OrbitMinimum IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Aubin

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {ι : Type*} {l : Filter ι}
    {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    {Ω P Q : Forms n Y} {A : ι → Forms n Y}
    {p q w χ : Y → ℝ} {u v : ι → Y → ℝ}

/- A global approximation in the same smooth potential class used to
test the Monge–Ampère measures. -/
omit [BorelSpace Y] in
theorem smooth_test_approx (hw : Continuous w) {ε : ℝ} (he : 0 < ε) :
    ∃ χ : Y → ℝ, SmoothPotential (n := n) χ ∧ ∀ y, |w y - χ y| < ε := by
  let : IsManifold 𝓘(ℝ,Coord n) ∞ Y := underlyingRealManifold
  let U (y : Y) := Metric.ball (w y) ε
  have hloc (x : Y) : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ U y := by
    refine ⟨w x,?_⟩
    filter_upwards [hw.continuousAt (Metric.ball_mem_nhds (w x) he)] with y hy
    exact Metric.mem_ball.mpr ((dist_comm _ _).trans_lt (Metric.mem_ball.mp hy))
  obtain ⟨f,hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    𝓘(ℝ,Coord n) (n := ⊤) (t := U) (fun y => convex_ball _ _) hloc
  refine ⟨f,RoofPartition.potential f.property,fun y => ?_⟩
  rw [← Real.dist_eq,dist_comm]
  exact Metric.mem_ball.mp (hf y)

section WeakTest

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} {μ : ι → Measure X}

private theorem integral_close (ρ : Measure X) [IsFiniteMeasure ρ]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    {r : ℝ} (h : ∀ y, |f y - g y| ≤ r) :
    |(∫ y, f y ∂ρ) - (∫ y, g y ∂ρ)| ≤ r * ρ.real univ := by
  rw [← integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact h y)

/-- Continuous test functions may vary uniformly with the measures.
It suffices to test a uniformly dense set of continuous functions. -/
theorem tendsto_uniform_weak_test [IsFiniteMeasure ν] [∀ i, IsFiniteMeasure (μ i)]
    (hm : ∀ i, (μ i).real univ = ν.real univ)
    {f : X → ℝ} {g : ι → X → ℝ} (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hc : TendstoUniformly g f l)
    (h : ∀ δ > (0:ℝ), ∃ χ : X → ℝ, Continuous χ ∧ (∀ x, |f x - χ x| < δ) ∧
      Tendsto (fun i => ∫ y, χ y ∂μ i) l (𝓝 (∫ y, χ y ∂ν))) :
    Tendsto (fun i => ∫ y, g i y ∂μ i) l (𝓝 (∫ y, f y ∂ν)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let δ := ε / (3 * ν.real univ + 1)
  have hd : 0 < δ := div_pos he (by positivity)
  have hd' : δ * (3 * ν.real univ + 1) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨φ,hφ,hnear,ht⟩ := h δ hd
  filter_upwards [Metric.tendstoUniformly_iff.mp hc δ hd,
    Metric.tendsto_nhds.mp ht δ hd] with i hi hi'
  have h₁ := integral_close (μ i) hf (hg i) (r := δ) fun x =>
    (Real.dist_eq _ _ ▸ hi x : |f x - g i x| < δ).le
  have h₂ := integral_close (μ i) hf hφ fun x => (hnear x).le
  have h₃ := integral_close ν hf hφ fun x => (hnear x).le
  rw [hm i] at h₁ h₂
  rw [Real.dist_eq] at hi' ⊢
  rw [abs_le] at h₁ h₂ h₃
  rw [abs_lt] at hi' ⊢
  constructor <;> linarith

end WeakTest

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
private theorem twice_represents (hp : RepresentsForm Ω P p) :
    ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      (Ω + P) c z a b = ((2:ℝ) • Ω) c z a b + ddc p c z a b := by
  intro c z hz a b
  change Ω c z a b + P c z a b = 2 * Ω c z a b + ddc p c z a b
  rw [hp.2.2 c z hz]
  ring

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
private theorem represents_add_real (hp : RepresentsForm Ω P p) (r : ℝ) :
    RepresentsForm Ω P (fun y => p y + r) := by
  refine ⟨⟨hp.1.1.add continuous_const, fun c => (hp.1.2 c).add contDiffOn_const⟩,
    hp.2.1,fun c z hz a b => ?_⟩
  rw [ddc_plus,hp.2.2 c z hz]

/-- Apply the ordered estimate in both directions after adding a constant.
The two unknown Aubin–Mabuchi differences cancel. -/
theorem smooth_test_lipschitz (hΩ : Kahler Ω) (hχ : SmoothPotential (n := n) χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P Q : Forms n Y} {p q : Y → ℝ} {r : ℝ},
      RepresentsForm Ω P p → RepresentsForm Ω Q q → (∀ y, |p y - q y| ≤ r) →
      |(∫ y, χ y ∂volumeOf Q) - (∫ y, χ y ∂volumeOf P)| ≤ C * r := by
  obtain ⟨K,hK,h⟩ := test_variation hΩ hχ
  refine ⟨K * (volumeOf ((2:ℝ) • Ω)).real univ,by positivity,?_⟩
  intro P Q p q r hp hq hr
  have hp' := represents_add_real hp r
  have hq' := represents_add_real hq r
  have h₁ := h p _ P Q hp.1 hq'.1 hp.2.1 hq.2.1 hp.2.2 hq'.2.2
    (fun y => by linarith [(abs_le.mp (hr y)).2])
  have h₂ := h q _ Q P hq.1 hp'.1 hq.2.1 hp.2.1 hq.2.2 hp'.2.2
    (fun y => by linarith [(abs_le.mp (hr y)).1])
  rw [AM_add_const (kahler_double_ref hΩ) hq.1 (kahler_sum_forms hΩ hq.2.1)
    (twice_represents hq)] at h₁
  rw [AM_add_const (kahler_double_ref hΩ) hp.1 (kahler_sum_forms hΩ hp.2.1)
    (twice_represents hp),abs_sub_comm] at h₂
  linarith only [h₁,h₂]

theorem smooth_test_tendsto (hΩ : Kahler Ω) (hP : RepresentsForm Ω P p)
    (hA : ∀ i, RepresentsForm Ω (A i) (u i)) (hu : TendstoUniformly u p l)
    (hχ : SmoothPotential (n := n) χ) :
    Tendsto (fun i => ∫ y, χ y ∂volumeOf (A i)) l (𝓝 (∫ y, χ y ∂volumeOf P)) := by
  obtain ⟨C,hC,h⟩ := smooth_test_lipschitz hΩ hχ
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let δ := ε / (C+1)
  have hd : 0 < δ := div_pos he (by positivity)
  have hd' : δ * (C+1) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [Metric.tendstoUniformly_iff.mp hu δ hd] with i hi
  rw [Real.dist_eq]
  refine (h hP (hA i) (r := δ) ?_).trans_lt (by linarith)
  intro y
  simpa only [Real.dist_eq] using (hi y).le


theorem volumeOf_tendsto (hΩ : Kahler Ω) (hP : RepresentsForm Ω P p)
    (hA : ∀ i, RepresentsForm Ω (A i) (u i)) (hu : TendstoUniformly u p l)
    (hw : Continuous w) (hv : ∀ i, Continuous (v i)) (hc : TendstoUniformly v w l) :
    Tendsto (fun i => ∫ y, v i y ∂volumeOf (A i)) l
      (𝓝 (∫ y, w y ∂volumeOf P)) := by
  let _ := Orbit.volume_finite hP.2.1
  let : ∀ i, IsFiniteMeasure (volumeOf (A i)) := fun i => Orbit.volume_finite (hA i).2.1
  refine tendsto_uniform_weak_test (μ := fun i => volumeOf (A i)) (ν := volumeOf P)
    (f := w) (g := v) (l := l)
    (fun i => ?_) hw hv hc ?_
  · exact (Aubin.volume_eq hΩ (hA i).1 (hA i).2.1 (hA i).2.2).trans
      (Aubin.volume_eq hΩ hP.1 hP.2.1 hP.2.2).symm
  · intro δ hd
    obtain ⟨φ,hφ,hd'⟩ := smooth_test_approx (n := n) hw hd
    exact ⟨φ,hφ.1,hd',smooth_test_tendsto hΩ hP hA hu hφ⟩

theorem volume_tendsto (hΩ : Kahler Ω) (hP : RepresentsForm Ω P p)
    (hA : ∀ i, RepresentsForm Ω (A i) (u i)) (hu : TendstoUniformly u p l)
    (hw : Continuous w) (hv : ∀ i, Continuous (v i)) (hc : TendstoUniformly v w l) :
    Tendsto (fun i => ∫ y, v i y ∂kahlerVolume (A i)) l
      (𝓝 (∫ y, w y ∂kahlerVolume P)) := by
  have hvol {Q : Forms n Y} (hQ : Kahler Q) : kahlerVolume Q = volumeOf Q :=
    ((volumeOf_eq_dV hQ).trans (dV_eq_kahlerVolume hQ)).symm
  have he (φ : Y → ℝ) {Q : Forms n Y} (hQ : Kahler Q) :
      (∫ y, φ y ∂kahlerVolume Q) = (∫ y, φ y ∂volumeOf Q) :=
    congrArg (fun μ : Measure Y => ∫ y, φ y ∂μ) (hvol hQ)
  have hlim := volumeOf_tendsto hΩ hP hA hu hw hv hc
  rw [he w hP.2.1]
  exact hlim.congr' (Eventually.of_forall (fun i => (he (v i) (hA i).2.1).symm))

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
