import ComplexFiberBundle.Geometry.Mabuchi.RoofTestPath
import ComplexFiberBundle.Geometry.Mabuchi.RoofPolarization
import ComplexFiberBundle.Geometry.Mabuchi.SmallPotential
import ComplexFiberBundle.Geometry.Mabuchi.RoofAubinSegment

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
private theorem double_ref {Ω A : Forms n Y} {u : Y → ℝ}
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b)
    (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
    (Ω + A) c z a b = ((2:ℝ) • Ω) c z a b + ddc u c z a b := by
  change Ω c z a b + A c z a b = 2 * Ω c z a b + ddc u c z a b
  rw [ha c z hz]
  ring

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
theorem kahler_double_ref (hΩ : Kahler Ω) : Kahler ((2:ℝ) • Ω) := by
  have h : (2:ℝ) • Ω = Ω + Ω := by
    funext c z
    ext a b
    exact two_mul (Ω c z a b)
  rw [h]
  exact kahler_sum_forms hΩ hΩ

/-- A single constant for each smooth test controls its Monge–Ampère
integral along all ordered pairs in the fixed Kähler class. The energy on
the right is taken with respect to twice the reference form. -/
theorem test_variation (hΩ : Kahler Ω) (hχ : SmoothPotential (n := n) χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u v : Y → ℝ) (A B : Forms n Y),
      SmoothPotential (n := n) u → SmoothPotential (n := n) v →
      Kahler A → Kahler B →
      (∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, A c z a b = Ω c z a b + ddc u c z a b) →
      (∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b, B c z a b = Ω c z a b + ddc v c z a b) →
      (∀ y, u y ≤ v y) →
      |(∫ y, χ y ∂volumeOf B) - (∫ y, χ y ∂volumeOf A)| ≤
        K * (AM ((2:ℝ) • Ω) v - AM ((2:ℝ) • Ω) u) := by
  obtain ⟨K,hK,h⟩ := test_density_bound_of_deformation (χ := χ) hΩ (small_potential hΩ hχ)
  refine ⟨K/2, by positivity, ?_⟩
  intro u v A B hu hv hA hB ha hb hle
  have hw := smoothSub hv hu
  have h₀ (y : Y) : 0 ≤ (v-u) y := sub_nonneg.mpr (hle y)
  have he (c : Patch n Y) (z : Coord n) (hz : z ∈ c.dom) (a b : Coord n) :
      B c z a b = A c z a b + ddc (v - u) c z a b := by
    rw [hb c z hz,ha c z hz]
    linarith only [realDDC_sub hv hu c z hz a b]
  have ht := test_path_bound hΩ hA hB hχ hw h₀ he h
  rw [AM_segment (kahler_double_ref hΩ) hu hv (kahler_sum_forms hΩ hA)
    (kahler_sum_forms hΩ hB) (double_ref ha) (double_ref hb)]
  exact ht

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
