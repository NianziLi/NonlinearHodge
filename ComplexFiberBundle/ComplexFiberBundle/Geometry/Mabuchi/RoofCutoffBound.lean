import ComplexFiberBundle.Geometry.Mabuchi.RoofGlobal
import ComplexFiberBundle.Geometry.Mabuchi.PatchCutoffIntegral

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

open scoped Classical

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] in
theorem roof_semi_at (hA : Kahler A) (c : Patch n Y)
    {z : Coord n} (hz : z ∈ c.dom) : RoofSemi (A c z) := by
  obtain ⟨ha,hi,hp,_⟩ := (hA.1 c).2.2 z hz
  refine ⟨ha,hi,?_⟩
  intro a
  by_cases h : a = 0
  · simp [h]
  · exact (hp a h).le

/-- Return to the manifold measure for a cutoff supported on a single
patch. The chart-level estimate need only hold eventually along the
sequence of global realizations. -/
theorem cutoff_improvement (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hA : Kahler A) (hB : Kahler B)
    (c : Patch n Y) (x : Coord n) {r : ℝ} (hd : ball x r ⊆ c.dom)
    (χ : Y → ℝ) (hχ : SmoothPotential (n := n) χ)
    (hn : ∀ y, 0 ≤ χ y) (hs : tsupport χ ⊆ c.param '' ball x r)
    (δ : ℝ) (p : ℕ → Coord n → ℝ)
    (hbound : ∀ φ : Coord n → ℝ, Continuous φ → HasCompactSupport φ →
      tsupport φ ⊆ ball x r → (∀ z, 0 ≤ φ z) →
      ∀ᶠ j in atTop, (∫ z in ball x r, φ z *
        volumeCoefficient (roofForm (Ω c z) (fderiv ℝ (fderiv ℝ (p j)) z)) ∂coordHaar n) ≤
        (∫ z in ball x r, φ z * (if rooftop Ω u v (c.param z) = u (c.param z)
          then volumeCoefficient (A c z) else 0) ∂coordHaar n) +
        (∫ z in ball x r, φ z * (if rooftop Ω u v (c.param z) = v (c.param z)
          then volumeCoefficient (B c z) else 0) ∂coordHaar n) + δ)
    (hl : ∀ᶠ j in atTop, ∃ (F : Y → ℝ) (C : Forms n Y), Endpoint Ω F ∧
      (∀ y, w y ≤ F y ∧ F y < min (u y) (v y)) ∧ Kahler C ∧
      (∀ (d : Patch n Y) z, z ∈ d.dom → ∀ a b,
        C d z a b = Ω d z a b + ddc F d z a b) ∧
      ∀ z ∈ ball x r, C c z = roofForm (Ω c z) (fderiv ℝ (fderiv ℝ (p j)) z)) :
    ∃ (F : Y → ℝ) (C : Forms n Y), Endpoint Ω F ∧
      (∀ y, w y ≤ F y ∧ F y < min (u y) (v y)) ∧ Kahler C ∧
      (∀ (d : Patch n Y) z, z ∈ d.dom → ∀ a b,
        C d z a b = Ω d z a b + ddc F d z a b) ∧
      (∫ y, χ y ∂volumeOf C) ≤
        (∫ y in {y | rooftop Ω u v y = u y}, χ y ∂volumeOf A) +
        (∫ y in {y | rooftop Ω u v y = v y}, χ y ∂volumeOf B) + δ := by
  obtain ⟨φ,hφ,hφn,hφk,hφs,_,hc⟩ := patch_cutoff_integral c isOpen_ball hd hχ.1 hn hs
  obtain ⟨hP,hQ⟩ := rooftop_contact_measurable hu hv
  have hi := hbound φ hφ hφk hφs hφn
  obtain ⟨j,⟨F,C,hF,hg,hC,he,he'⟩,hj⟩ := (hl.and hi).exists
  refine ⟨F,C,hF,hg,hC,he,?_⟩
  rw [hc A hA _ hP,hc B hB _ hQ,← setIntegral_univ,hc C hC univ MeasurableSet.univ]
  refine le_trans (le_of_eq ?_) hj
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  simp only [mem_univ,ite_true,he' z hz]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end