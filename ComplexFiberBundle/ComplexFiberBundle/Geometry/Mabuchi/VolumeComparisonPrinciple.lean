import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff ENNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Aubin

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A B : Forms n Y} {u v : Y → ℝ} {χ : ℝ → ℝ}

open private variation from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

/-- An increasing test of a potential has nonnegative derivative in the
direction of the Kähler gradient of that potential. -/
lemma gradient_test_nonneg (hA : Kahler A) (hu : SmoothPotential (n := n) u)
    (hc : ContDiff ℝ ∞ χ) (hm : Monotone χ) (y : Y) :
    0 ≤ gradientAction A u (χ ∘ u) y := by
  let c := selectedChart n y
  let z := reader c y
  have hy : y ∈ chartSet c := selected_mem _
  have hz : z ∈ c.dom := (readSpec c hy).1
  let X := field A u c z
  have hX : 0 ≤ fderiv ℝ (u ∘ c.param) z X := by
    rw [← ((variation hA hu).2 c z hz).2]
    change 0 ≤ metricOf n (A c z) X X
    by_cases h : X = 0
    · simp [h]
    exact (((hA.1 c).2.2 z hz).2.2.1 X h).le
  have h₁ := ((hu.2 c).contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)
  have h₂ := hc.differentiable (by simp) ((u ∘ c.param) z)
  change 0 ≤ fderiv ℝ (χ ∘ (u ∘ c.param)) z X
  rw [(h₂.hasDerivAt.comp_hasFDerivAt z h₁.hasFDerivAt).fderiv,smul_apply,smul_eq_mul]
  exact mul_nonneg hm.deriv_nonneg hX

/-- Along the Kähler segment the integral of any smooth increasing test of the
endpoint potential difference is decreasing. -/
lemma smooth_weight_comparison (hA : Kahler A) (hB : Kahler B)
    (hu : SmoothPotential (n := n) u)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, B c z a b = A c z a b + ddc u c z a b)
    (hc : ContDiff ℝ ∞ χ) (hm : Monotone χ) :
    (∫ y, χ (u y) ∂volumeOf B) ≤ ∫ y, χ (u y) ∂volumeOf A := by
  have hv : SmoothPotential (n := n) (χ ∘ u) :=
    ⟨hc.continuous.comp hu.1, fun c => hc.comp_contDiffOn (hu.2 c)⟩
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :=
    pairing_deriv_s hA hB hu hv he hs
  have ha : AntitoneOn (Pairing A B (χ ∘ u)) (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      have hk := blend_kahler hA hB hs'
      rw [(hd s hs').deriv,green hA hk hu hv]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (integral_nonpos fun y => neg_nonpos.mpr (gradient_test_nonneg hk hu hc hm y))
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have h := ha h₀ h₁ zero_le_one
  rw [pairing_eq hA hB hv h₁,pairing_eq hA hB hv h₀,blend_one,blend_zero] at h
  exact h

private def stepTest (k : ℕ) (x : ℝ) := Real.smoothTransition ((k:ℝ) * x)

private lemma step_smooth (k : ℕ) : ContDiff ℝ ∞ (stepTest k) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private lemma step_mono (k : ℕ) : Monotone (stepTest k) :=
  Real.smoothTransition.monotone.comp (fun _ _ h => mul_le_mul_of_nonneg_left h (by positivity))

private theorem step_tendsto {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (μ : Measure Z) [IsFiniteMeasure μ] {w : Z → ℝ} (hw : Continuous w) :
    Tendsto (fun k => ∫ z, stepTest k (w z) ∂μ) atTop (𝓝 (μ.real {z | 0 < w z})) := by
  let S := {z | 0 < w z}
  have hS : MeasurableSet S := (isOpen_lt continuous_const hw).measurableSet
  have h : (∫ z, S.indicator (fun _ => (1:ℝ)) z ∂μ) = μ.real S := by
    rw [integral_indicator hS,setIntegral_const]
    simp
  rw [← show (∫ z, S.indicator (fun _ => (1:ℝ)) z ∂μ) = μ.real {z | 0 < w z} from h]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun k => ((step_smooth k).continuous.comp hw).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact ae_of_all μ fun z => by
      rw [stepTest, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
  · refine ae_of_all μ fun z => ?_
    apply tendsto_const_nhds.congr'
    by_cases hz : 0 < w z
    · obtain ⟨N,hN⟩ := exists_nat_ge (1 / w z)
      filter_upwards [eventually_ge_atTop N] with k hk
      rw [indicator_of_mem (show z ∈ S from hz)]
      exact (Real.smoothTransition.one_of_one_le
        ((div_le_iff₀ hz).mp (hN.trans (Nat.cast_le.mpr hk)))).symm
    · refine Eventually.of_forall fun k => ?_
      rw [indicator_of_notMem (show z ∉ S from hz)]
      exact (Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (not_lt.mp hz))).symm

/-- The smooth Monge–Ampère comparison principle on the strict sublevel set.
A smooth cutoff vanishing on the nonpositive half-line avoids any assumption
about the measure of the contact set. -/
theorem volume_comparison (_hΩ : Kahler Ω) (hu : SmoothPotential (n := n) u)
    (hv : SmoothPotential (n := n) v) (hA : Kahler A) (hB : Kahler B)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (hf : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, B c z a b = Ω c z a b + ddc v c z a b) :
    volumeOf B {y | u y < v y} ≤ volumeOf A {y | u y < v y} := by
  have hw := smoothSub hv hu
  have hab (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
      B c z a b = A c z a b + ddc (v - u) c z a b := by
    rw [hf c z hz, he c z hz]
    linarith only [realDDC_sub hv hu c z hz a b]
  let _ := volume_finite hA
  let _ := volume_finite hB
  have h := le_of_tendsto_of_tendsto
    (step_tendsto (volumeOf B) hw.1) (step_tendsto (volumeOf A) hw.1)
    (Eventually.of_forall fun k => smooth_weight_comparison hA hB hw hab (step_smooth k) (step_mono k))
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa only [Pi.sub_apply,sub_pos,Measure.real] using h

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
