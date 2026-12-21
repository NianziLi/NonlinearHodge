import Mathlib
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKConservation
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKAntiTrace
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicVariation
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
namespace ComplexFiberBundle.Geometry.KahlerFibrations.CscK

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ}


variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y] [MeasurableSpace Y]

open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]

/-- Scalar-curvature rigidity in divergence form. A real gradient
whose linearized scalar curvature is locally constant is holomorphic. -/
theorem gradient_holomorphic {om : Forms n Y} (ho : Kahler om)
    {W : Patch n Y → Coord n → Coord n} {u : Y → ℝ}
    (hl : PoissonFieldLaw W) (hw : ∀ c, ContDiffOn ℝ ∞ (W c) c.dom)
    (hu : ∀ c : Patch n Y, ContDiffOn ℝ ∞ (u ∘ c.param) c.dom)
    (hg : ∀ c : Patch n Y, ∀ z ∈ c.dom, ∀ v,
      om c z (W c z) (Complex.I • v) = fderiv ℝ (u ∘ c.param) z v)
    (hc : ∀ c, ∀ x ∈ c.dom, ∀ᶠ y in 𝓝 x,
      traceA (om c y) (localExterior (variationCovector (om c) (W c)) y) =
      traceA (om c x) (localExterior (variationCovector (om c) (W c)) x)) :
    ∀ c, ContDiffOn ℂ ∞ (W c) c.dom := by
  obtain ⟨R,hLR,hR,he⟩ := energy_divergence ho hl hw hu hg hc
  have htr (c : Patch n Y) (x : Coord n) (hx : x ∈ c.dom) :
      0 ≤ wdiv (om c) (R c) x ∧
      (wdiv (om c) (R c) x = 0 → ∀ v, fderiv ℝ (W c) x (Complex.I • v) =
        Complex.I • fderiv ℝ (W c) x v) := by
    have hn := c.openDom.mem_nhds hx
    rw [he c x hx]
    apply antiTrace_nonneg ho c hx
    apply antiPart_symm_gradient ho c hx (W c) (u ∘ c.param)
      ((hw c).contDiffAt hn) ((hu c).contDiffAt hn)
    filter_upwards [hn] with z hz using hg c z hz
  have hz := wdiv_zero_of_nonneg ho hLR hR fun c x hx => (htr c x hx).1
  intro c
  apply differentiableOn_contDiffOn_complex c.openDom
  intro x hx
  exact (differentiableAt_complex_of_real
    (((hw c).contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp))
    ((htr c x hx).2 (hz c x hx))).differentiableWithinAt

end ComplexFiberBundle.Geometry.KahlerFibrations.CscK
end
