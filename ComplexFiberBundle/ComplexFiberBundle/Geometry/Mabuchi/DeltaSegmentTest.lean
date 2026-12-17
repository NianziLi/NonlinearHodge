import ComplexFiberBundle.Geometry.Mabuchi.SegmentExistence
import ComplexFiberBundle.Geometry.Mabuchi.SegmentTest
import ComplexFiberBundle.Geometry.Mabuchi.DeltaEndpointSpeed
import Mathlib.Analysis.Convex.Deriv

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.Mabuchi
open IntegralTransport PotentialConnection OrbitMinimum WeakGeodesic Aubin

namespace ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

variable [CompactSpace Y] [T2Space Y] {Ω : Forms n Y} {r : ℝ}

private theorem subgeodesic_midpoint {U : ℝ → Y → ℝ}
    (hU : SmoothAlong (n := n) univ U) (hs : Subgeodesic Ω (U 0) (U 1) U) (y : Y) :
    timePotential U 0 y ≤ 2 * (envelope Ω (U 0) (U 1) (1/2) y - U 0 y) ∧
    2 * (U 1 y - envelope Ω (U 0) (U 1) (1/2) y) ≤ timePotential U 1 y := by
  have hh : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hm := hs.le_envelope hh y
  have hl := (hs.convex y).le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one) hh
    (by norm_num) (timeAt hU (t := 0) univ_mem y)
  have hr := (hs.convex y).slope_le_of_hasDerivAt hh (right_mem_Icc.mpr zero_le_one)
    (by norm_num) (timeAt hU (t := 1) univ_mem y)
  have hl' : timePotential U 0 y ≤ 2 * (U (1/2) y - U 0 y) := by
    refine hl.trans_eq ?_
    rw [slope_def_field]
    ring
  have hr' : 2 * (U 1 y - U (1/2) y) ≤ timePotential U 1 y := by
    refine le_trans (le_of_eq ?_) hr
    rw [slope_def_field]
    ring
  constructor <;> linarith only [hm,hl',hr']

/-- The endpoint test follows from paths with arbitrarily small positive
perturbation and the uniform integral error estimate. Both test functions
are actual time derivatives of the same smooth perturbed path. -/
theorem segmentTest_of_delta (hΩ : Kahler Ω) (hpaths : DeltaPathsExist Ω)
    (horder : DeltaIntegralOrder Ω r) :
    ∀ P Q p q, RepresentsForm Ω P p → RepresentsForm Ω Q q → SegmentTest Ω P Q p q r := by
  intro P Q p q hp hq M hM ε hε
  obtain ⟨K,hK,ho⟩ := horder P Q p q hp hq
  obtain ⟨η,hη,hsmall⟩ := delta_threshold hΩ hp.2.1 hq.2.1
  obtain ⟨δ,U,ρ,hδ,hl,hpath⟩ :=
    hpaths P Q p q hp hq (min η (ε/K)) (lt_min hη (div_pos hε hK))
  have ht := lt_min_iff.mp hl
  have herror : K * δ ≤ ε := by rw [mul_comm]; exact ((lt_div_iff₀ hK).mp ht.2).le
  have hmin (y : Y) :
      δ < 2 * volumeRatio Ω (ρ 0) y ∧ δ < 2 * volumeRatio Ω (ρ 1) y := by
    rw [hpath.hP,hpath.hQ]
    exact ⟨ht.1.trans_le (hsmall y).1,ht.1.trans_le (hsmall y).2⟩
  have hdiff (y : Y) : |U 1 y - U 0 y| ≤ M := by
    rw [hpath.h0,hpath.h1,abs_sub_comm]
    exact hM y
  obtain ⟨hs,hv⟩ := delta_speed hΩ hpath.hU hpath.hρ hpath.he hdiff hδ hmin hpath.hδ
  obtain ⟨hleft,hright⟩ := ho δ U ρ hδ hpath
  have hmid := subgeodesic_midpoint hpath.hU hs
  rw [hpath.h0,hpath.h1] at hmid
  exact ⟨timePotential U 0,timePotential U 1,
    (smoothTime hpath.hU (t := 0) univ_mem).1.measurable,
    (smoothTime hpath.hU (t := 1) univ_mem).1.measurable,
    fun y => (hv y).1,fun y => (hv y).2,fun y => (hmid y).1,fun y => (hmid y).2,
    hleft.trans (add_le_add le_rfl herror),hright.trans (add_le_add le_rfl herror)⟩

end ComplexFiberBundle.Geometry.Mabuchi.EndpointComparison
end
