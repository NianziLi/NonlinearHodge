import ComplexFiberBundle.Geometry.Mabuchi.AubinMabuchi
import ComplexFiberBundle.Geometry.Mabuchi.RoofInterpolation

noncomputable section
open Filter Set MeasureTheory
open scoped Manifold Topology ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open Orbit IntegralTransport PotentialConnection GeodesicTrace VolumeComparison
open MongeAmpere Aubin KahlerVolumeOrientation

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {Ω A B : Forms n Y} {u v χ : Y → ℝ}

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem kahler_sum_forms (hA : Kahler A) (hB : Kahler B) : Kahler (A + B) := by
  constructor
  · intro c
    obtain ⟨ha,ha₀,hap⟩ := hA.1 c
    obtain ⟨hb,hb₀,hbp⟩ := hB.1 c
    refine ⟨ha.add hb,fun z hz => ?_,fun z hz => ?_⟩
    · change A c z + B c z = 0
      rw [ha₀ z hz,hb₀ z hz]
      ext a b
      change (0:ℝ) + 0 = 0
      exact zero_add _
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hap z hz
    obtain ⟨k₁,k₂,k₃,k₄⟩ := hbp z hz
    refine ⟨fun a => ?_,fun a b => ?_,fun a h => add_pos (h₃ a h) (k₃ a h),?_⟩
    · change A c z a a + B c z a a = 0
      rw [h₁,k₁,zero_add]
    · exact congrArg₂ (· + ·) (h₂ a b) (k₂ a b)
    intro a b d
    have da := ((ha.contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have db := ((hb.contDiffAt (c.openDom.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have dh : fderiv ℝ ((A + B) c) z = fderiv ℝ (A c) z + fderiv ℝ (B c) z := (da.add db).fderiv
    rw [dh]
    simp only [add_apply]
    linear_combination h₄ a b d + k₄ a b d
  · intro c d z g hz hw hdiff he a b
    exact congrArg₂ (· + ·) (hA.2 c d z g hz hw hdiff he a b) (hB.2 c d z g hz hw hdiff he a b)

theorem linearize_chart_eq (hB : Kahler B) (hA : Kahler A)
    (hχ : SmoothPotential (n := n) χ) (c : Patch n Y) (hc : SmoothPatch c)
    {z : Coord n} (hz : z ∈ c.dom) :
    linearize B A χ (c.param z) =
      fderiv ℝ volumeCoefficient (A c z) (delta (χ ∘ c.param) z) / volumeCoefficient (B c z) := by
  have h := ratio_deriv hB hA hχ (c.param z)
  simp_rw [ratio_in_chart hB hA hχ c hc hz] at h
  exact h.unique ((volume_line_deriv (A c z) (delta (χ ∘ c.param) z)).div_const _)

/-- Chartwise bounds for the first variation give a pointwise estimate of
the global Radon–Nikodym derivative. -/
lemma linearize_weight_bound (hΩ : Kahler Ω) (hB : Kahler B) (hA : Kahler A)
    (hχ : SmoothPotential (n := n) χ) {K : ℝ}
    (h : ∀ (c : Patch n Y) z, z ∈ c.dom →
      |fderiv ℝ volumeCoefficient (A c z) (delta (χ ∘ c.param) z)| ≤
        K * volumeCoefficient (Ω c z + A c z)) (y : Y) :
    |linearize B A χ y| ≤ K * weight B (Ω + A) 1 y := by
  obtain ⟨c,hc,hy⟩ := smoothPatchCover (n := n) y
  obtain ⟨hz,he,_⟩ := readSpec c hy
  obtain ⟨ha,hJ,hp,_⟩ := (hB.1 c).2.2 _ hz
  have hd := positiveVolumeCoefficient _ ha hJ hp
  rw [← he,linearize_chart_eq hB hA hχ c hc hz,
    weight_chart hB (kahler_sum_forms hΩ hA) c hz,blend_one,abs_div,abs_of_pos hd,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h c _ hz) hd.le

/-- Integrating the bound requires the test function in the variation to be nonnegative. -/
lemma linearize_integral_bound (hΩ : Kahler Ω) (hB : Kahler B) (hA : Kahler A)
    (hu : SmoothPotential (n := n) u) (hne : ∀ y, 0 ≤ u y) {K : ℝ}
    (h : ∀ y, |linearize B A χ y| ≤ K * weight B (Ω + A) 1 y) :
    |∫ y, u y * linearize B A χ y ∂dV B| ≤ K * ∫ y, u y ∂volumeOf (Ω + A) := by
  let _ := volume_finite hB
  have hs := kahler_sum_forms hΩ hA
  let g := fun y => K * (weight B (Ω + A) 1 y * u y)
  have hi : Integrable g (dV B) := by
    rw [← volumeOf_eq_dV hB]
    have hg : Continuous g := continuous_const.mul ((weight_cont hB hs 1).mul hu.1)
    exact integrableOn_univ.mp (hg.continuousOn.integrableOn_compact isCompact_univ)
  have hb (y : Y) : ‖u y * linearize B A χ y‖ ≤ g y := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hne y)]
    apply (mul_le_mul_of_nonneg_left (h y) (hne y)).trans_eq
    unfold g
    ring
  have ht := norm_integral_le_of_norm_le hi (ae_of_all _ hb)
  rw [Real.norm_eq_abs] at ht
  have he := pairing_eq hB hs hu (s := 1) ⟨zero_le_one,le_rfl⟩
  rw [blend_one] at he
  rw [← he]
  exact ht.trans_eq (integral_const_mul _ _)

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
