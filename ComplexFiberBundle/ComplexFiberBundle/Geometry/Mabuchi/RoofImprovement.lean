import ComplexFiberBundle.Geometry.Mabuchi.RoofCutoffBound
import ComplexFiberBundle.Geometry.Mabuchi.RoofContactLimit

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

/-- Smooth realizations with locally convergent Hessians improve the fixed
test integral up to an arbitrary error. The contact sets on the right are
the global ones, independently of the local obstacle and the realization. -/
theorem improve_with_realizations (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hA : Kahler A) (hB : Kahler B)
    (ha : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      A c z a b = Ω c z a b + ddc u c z a b)
    (hb : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      B c z a b = Ω c z a b + ddc v c z a b)
    (c : Patch n Y) (x : Coord n) {r : ℝ} (hr : 0 < r)
    (hdom : closedBall x (4*r) ⊆ c.dom)
    (χ : Y → ℝ) (hχ : SmoothPotential (n := n) χ)
    (hn : ∀ y, 0 ≤ χ y) (hs : tsupport χ ⊆ c.param '' ball x r)
    (δ : ℝ) (hδ : 0 < δ)
    {H f : Coord n → ℝ}
    (hf : LocalRoof.Candidate (Ω c) H x r f)
    (hH : ∀ z ∈ ball x r, H z = min (u (c.param z)) (v (c.param z)))
    (hlaw : ∀ᵐ z ∂coordHaar n, z ∈ ball x (3*r) →
      LocalRoof.HessianLaw (Ω c) H x r (u ∘ c.param) (v ∘ c.param) z)
    (hle : ∀ z ∈ ball x r, LocalRoof.envelope (Ω c) H x r z ≤ rooftop Ω u v (c.param z))
    (p : ℕ → Coord n → ℝ)
    (hp : ∀ j, ContDiffOn ℝ ∞ (p j) (ball x r)) {M : ℝ}
    (hbd : ∀ j, ∀ z ∈ ball x r, ‖fderiv ℝ (fderiv ℝ (p j)) z‖ ≤ M)
    (ht : ∀ z ∈ ball x r,
      DifferentiableAt ℝ (fderiv ℝ (LocalRoof.envelope (Ω c) H x r)) z →
      Tendsto (fun j => fderiv ℝ (fderiv ℝ (p j)) z) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ (LocalRoof.envelope (Ω c) H x r)) z)))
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
  have hd : ball x r ⊆ c.dom :=
    (ball_subset_ball (by linarith : r ≤ 4*r)).trans (ball_subset_closedBall.trans hdom)
  refine cutoff_improvement hu hv hA hB c x hd χ hχ hn hs δ p ?_ hl
  intro φ hφ hφk hφs hφn
  obtain ⟨hP,hQ⟩ := rooftop_contact_measurable hu hv
  obtain ⟨hpu,hqv⟩ := rooftop_transfer hu hv c hle
  exact roof_mass_eventually (μ := coordHaar n) (u := u ∘ c.param) (v := v ∘ c.param)
    (A := Ω c) (B := A c) (C := B c) (p := p) (b := M)
    (P := c.param ⁻¹' {y | rooftop Ω u v y = u y})
    (Q := c.param ⁻¹' {y | rooftop Ω u v y = v y})
    hr hf hH hlaw hφ hφk hφs hφn
    ((hu.base.1 c).1.continuousOn.mono hd)
    ((hA.1 c).1.continuousOn.mono hd) ((hB.1 c).1.continuousOn.mono hd)
    (fun _ hz => roof_semi_at hu.base c (hd hz))
    (fun _ hz => roof_semi_at hA c (hd hz)) (fun _ hz => roof_semi_at hB c (hd hz))
    (fun z hz => ha c z (hd hz)) (fun z hz => hb c z (hd hz))
    (patch_param_measurable c hP) (patch_param_measurable c hQ)
    hpu hqv hp (fun j z hz => hbd j z (hφs hz)) ht hδ

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end