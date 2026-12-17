import ComplexFiberBundle.Geometry.Mabuchi.RoofWeight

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
theorem blend_add_left (Ω A B : Forms n Y) (s : ℝ) :
    blend (Ω + A) (Ω + B) s = Ω + blend A B s := by
  funext c z
  ext a b
  rw [blend_apply]
  change (1-s) * (Ω c z a b + A c z a b) + s * (Ω c z a b + B c z a b) =
      Ω c z a b + blend A B s c z a b
  rw [blend_apply]
  ring

private theorem slice_snd (F : ℝ → ℝ) (h : ContDiff ℝ ∞ (fun x : ℝ × ℝ => F x.2)) :
    ContDiff ℝ ∞ F := by
  have hv : ContDiff ℝ ∞ (fun t : ℝ => ((0:ℝ),t)) := contDiff_const.prodMk contDiff_id
  exact h.comp hv

private theorem smooth_pairing_segment (hA : Kahler A) (hB : Kahler B)
    (hχ : SmoothPotential (n := n) χ) :
    ContDiff ℝ ∞ (Pairing A B χ) := by
  exact slice_snd (Pairing A B χ) (pairing_smooth (ρ := fun _ => B) (U := fun _ => χ)
    hA (fun _ => hB) (regular_const hB) (along_const hχ))

/-- Integrate the first variation after switching the two test functions by
Green symmetry. The control term uses the augmented Kähler segment. -/
theorem test_path_bound (hΩ : Kahler Ω) (hA : Kahler A) (hB : Kahler B)
    (hχ : SmoothPotential (n := n) χ) (hu : SmoothPotential (n := n) u)
    (hne : ∀ y, 0 ≤ u y)
    (he : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, B c z a b = A c z a b + ddc u c z a b)
    {K : ℝ}
    (h : ∀ C : Forms n Y, Kahler C → ∀ (c : Patch n Y) z, z ∈ c.dom →
      |fderiv ℝ volumeCoefficient (C c z) (delta (χ ∘ c.param) z)| ≤
        K * volumeCoefficient (Ω c z + C c z)) :
    |(∫ y, χ y ∂volumeOf B) - (∫ y, χ y ∂volumeOf A)| ≤ K / 2 *
      ∫ s in (0:ℝ)..1, ∫ y, u y ∂volumeOf (blend (Ω + A) (Ω + B) s) := by
  let F := Pairing A B χ
  let G := Pairing (Ω + A) (Ω + B) u
  have hf : ContDiff ℝ ∞ F := smooth_pairing_segment hA hB hχ
  have ha := kahler_sum_forms hΩ hA
  have hb := kahler_sum_forms hΩ hB
  have hg : Continuous G := (smooth_pairing_segment ha hb hu).continuous
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖deriv F s‖ ≤ K/2 * G s := by
    have hk := blend_kahler hA hB hs
    have hl := linearize_weight_bound hΩ hA hk hχ (h _ hk)
    have hi := linearize_integral_bound hΩ hA hk hu hne hl
    change ‖deriv (Pairing A B χ) s‖ ≤ K/2 * Pairing (Ω+A) (Ω+B) u s
    rw [(pairing_deriv_s hA hB hu hχ he hs).deriv,
      green_symmetry hA hk hu hχ,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num),
      pairing_eq ha hb hu hs,blend_add_left]
    linarith only [hi]
  have hj := intervalIntegral.norm_integral_le_of_norm_le
    (μ := volume) (a := 0) (b := 1) (f := deriv F) (g := fun s => K/2 * G s)
    zero_le_one (ae_of_all _ fun s hs => hd s (Ioc_subset_Icc_self hs))
    ((continuous_const.mul hg).intervalIntegrable _ _)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := deriv F) (a := 0) (b := 1)
    (fun s _ => (hf.differentiable (by simp) s).hasDerivAt)
    ((hf.continuous_deriv (by simp)).intervalIntegrable 0 1)
  rw [hft,Real.norm_eq_abs,intervalIntegral.integral_const_mul] at hj
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  unfold F at hj
  rw [pairing_eq hA hB hχ h₁,pairing_eq hA hB hχ h₀,blend_one,blend_zero] at hj
  apply hj.trans_eq
  apply congrArg (K/2 * ·)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  exact pairing_eq ha hb hu hs

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
