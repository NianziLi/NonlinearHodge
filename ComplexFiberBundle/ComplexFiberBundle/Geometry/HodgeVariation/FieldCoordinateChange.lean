import ComplexFiberBundle.Geometry.HodgeVariation.BarTransport
import ComplexFiberBundle.Geometry.HodgeVariation.CurveHeatManifold
import ComplexFiberBundle.Geometry.HodgeVariation.GroupAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.FlatHiggsField

noncomputable section
open Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.ComplexGeometry.AssociatedBundle
open ComplexFiberBundle.Geometry.HarmonicMetrics
open ComplexFiberBundle.Geometry.HarmonicMetrics.Horizontal

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
open Common
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X G : Type} {S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [ConnectedSpace G]
    {D : Type} [TopologicalSpace D] {Δ : Type*} [SMul Δ D]

open NonlinearHodge.PaperGeometry.LocalDolbeault
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (transition)
open ComplexConjugate

theorem bar_change {d : ℕ} {A C : ℂ →L[ℝ] Coord d} {T : Coord d →L[ℂ] Coord d}
    {φ : ℂ → ℂ} {x : ℂ} (hφ : DifferentiableAt ℂ φ x)
    (he : ∀ v, A v = T (C (fderiv ℝ φ x v))) :
    -coeff01 (A 1) (A (Complex.I • (1 : ℂ))) =
      T (conj (deriv φ x) • -coeff01 (C 1) (C (Complex.I • (1 : ℂ)))) := by
  have hd : fderiv ℂ φ x 1 = deriv φ x • (1:ℂ) := by rw [smul_eq_mul,mul_one]; rfl
  have h0 : coeff01 (A 1) (A (Complex.I • (1:ℂ))) =
      T (antiPart C (deriv φ x • (1:ℂ))) := by
    have hf (v : ℂ) : fderiv ℝ φ x v = fderiv ℂ φ x v := by rw [hφ.fderiv_restrictScalars ℝ]; rfl
    rw [he,he,hf,hf]
    simp only [map_smul,hd,antiPart_apply,coeff01,
      map_add]
  rw [h0,antiPart_smul,smul_neg,map_neg]
  rfl

theorem transition_analytic
    {f : X → S} (A : SmoothProjectiveCurves f)
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) (s : S) :
    let B := curveManifold A genus s
    letI := B.charted
    ∀ (p q : B.carrier) (x : B.model), x ∈ (chartAt B.model p).target →
      (chartAt B.model p).symm x ∈ (chartAt B.model q).source →
      AnalyticAt ℂ (transition p q) x := by
  intro B
  let := B.charted
  intro p q x hx hq
  let j := atlas (curveCoordinates A) (fiber_nonempty genus) s
  let e := (j.e p.val).symm.trans (j.e q.val)
  have hd : DifferentiableOn ℂ e e.source := by
    intro w hw
    have h := j.compatible p.val q.val ((j.e p.val).symm w) ((j.e p.val).map_target hw.1) hw.2
    rw [(j.e p.val).right_inv hw.1] at h
    exact h.differentiableWithinAt
  exact hd.analyticAt (e.open_source.mem_nhds ⟨hx,hq⟩)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
