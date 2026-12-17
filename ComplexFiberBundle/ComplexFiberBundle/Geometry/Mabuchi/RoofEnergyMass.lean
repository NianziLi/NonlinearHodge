import ComplexFiberBundle.Geometry.Mabuchi.RoofAggregation
import ComplexFiberBundle.Geometry.Mabuchi.RoofAubinSequence
import ComplexFiberBundle.Geometry.Mabuchi.RoofTestVariation

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {Ω : Forms n Y} {u v : Y → ℝ}


open MeasureTheory Metric Orbit IntegralTransport
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

variable [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
  {w : Y → ℝ} {A B : Forms n Y}


open Aubin

/-- Pass from an improvement for each test function and each trial to the
combined contact mass estimate using a single maximizing sequence. -/
theorem contact_mass_of_improvements (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hA : Kahler A) (hB : Kahler B)
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    (himprove : ∀ (w : Y → ℝ), Endpoint Ω w → (∀ y, w y < min (u y) (v y)) →
    ∀ (c : Patch n Y) (x : Coord n) (r : ℝ), 0 < r →
    closedBall x (4*r) ⊆ c.dom →
    ∀ χ : Y → ℝ, SmoothPotential (n := n) χ →
    (∀ y, 0 ≤ χ y) → tsupport χ ⊆ c.param '' ball x r →
    ∀ δ : ℝ, 0 < δ →
    ∃ (F : Y → ℝ) (C : Forms n Y), Endpoint Ω F ∧
      (∀ y, w y ≤ F y ∧ F y < min (u y) (v y)) ∧ Kahler C ∧
      (∀ (d : Patch n Y) z, z ∈ d.dom → ∀ a b,
        C d z a b = Ω d z a b + ddc F d z a b) ∧
      (∫ y, χ y ∂volumeOf C) ≤
        (∫ y in {y | rooftop Ω u v y = u y}, χ y ∂volumeOf A) +
        (∫ y in {y | rooftop Ω u v y = v y}, χ y ∂volumeOf B) + δ) :
    (volumeOf A).real univ ≤
      (volumeOf A).real {y | rooftop Ω u v y = u y} +
      (volumeOf B).real {y | rooftop Ω u v y = v y} := by
  obtain ⟨w,C,hw,hC,hc,hsup⟩ := roof_near_sup hu hv
  apply aggregate_roof hu v hA hB ha w C (fun j => (hw j).1) hC hc
  intro c x r hr hdom χ hχ hn hs δ hδ
  obtain ⟨K,hK,h⟩ := test_variation hu.base hχ
  let ε := δ / (2 * (K + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have he : K * ε ≤ δ/2 := by
    have eq : ε * (2 * (K + 1)) = δ := div_mul_cancel₀ δ (by positivity)
    linarith only [eq,hε]
  filter_upwards [hsup ε hε] with j hj
  obtain ⟨F,D,hF,hg,hD,hd,himp⟩ := himprove (w j) (hw j).1
    (fun y => lt_min_iff.mpr ((hw j).2 y)) c x r hr hdom χ hχ hn hs (δ / 2) (by positivity)
  have hnear := hj F ⟨hF,fun y => lt_min_iff.mp (hg y).2⟩
  have he' : K * (AM ((2:ℝ) • Ω) F - AM ((2:ℝ) • Ω) (w j)) ≤ δ/2 :=
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hnear) hK).trans he
  have htest := (h (w j) F (C j) D (hw j).1.smooth hF.smooth (hC j) hD (hc j) hd
    (fun y => (hg y).1)).trans he'
  linarith only [(abs_le.mp htest).1,himp]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end