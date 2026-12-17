import ComplexFiberBundle.Geometry.Mabuchi.RoofGlobal
import ComplexFiberBundle.Geometry.Mabuchi.RoofApproximation
import ComplexFiberBundle.Geometry.Mabuchi.LocalRoofHessian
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


open MeasureTheory Metric
open scoped NNReal

variable [T2Space Y] {w : Y → ℝ}

/-- A locally C¹,¹ envelope for the collar obstacle gives smooth global
improvements carrying a bounded, almost everywhere convergent Hessian
on the inner ball. -/
theorem realized_limits (hu : Endpoint Ω u) (hv : Endpoint Ω v)
    (hw : Endpoint Ω w) (hgap : ∀ y, w y < min (u y) (v y))
    (c : Patch n Y) (x : Coord n) {r : ℝ} (hr : 0 < r)
    (hdom : closedBall x (4*r) ⊆ c.dom)
    {H : Coord n → ℝ} {d : ℝ} (hd : 0 < d)
    (hf : LocalRoof.Candidate (Ω c) H x r (w ∘ c.param))
    (hH : ∀ z ∈ ball x r, H z = min (u (c.param z)) (v (c.param z)))
    (hU : ∀ z ∈ ball x ((5/2)*r),
      LocalRoof.envelope (Ω c) H x r z ≤ min (u (c.param z)) (v (c.param z)))
    (ho : ∀ z ∈ ball x ((5/2)*r), 2*r ≤ dist z x →
      LocalRoof.envelope (Ω c) H x r z = w (c.param z))
    (hi : ∀ z ∈ ball x r, w (c.param z) + d ≤ LocalRoof.envelope (Ω c) H x r z)
    (reg : ∀ z ∈ ball x (3*r), ∃ V, ∃ L : ℝ≥0, IsOpen V ∧ z ∈ V ∧ V ⊆ ball x (3*r) ∧
      DifferentiableOn ℝ (LocalRoof.envelope (Ω c) H x r) V ∧
      LipschitzOnWith L (fderiv ℝ (LocalRoof.envelope (Ω c) H x r)) V) :
    (∀ᵐ z ∂coordHaar n, z ∈ ball x (3*r) →
      LocalRoof.HessianLaw (Ω c) H x r (u ∘ c.param) (v ∘ c.param) z) ∧
    (∀ z ∈ ball x r, LocalRoof.envelope (Ω c) H x r z ≤ rooftop Ω u v (c.param z)) ∧
    ∃ (p : ℕ → Coord n → ℝ) (M : ℝ),
      (∀ j, ContDiffOn ℝ ∞ (p j) (ball x r)) ∧
      (∀ j, ∀ z ∈ ball x r, ‖fderiv ℝ (fderiv ℝ (p j)) z‖ ≤ M) ∧
      (∀ z ∈ ball x r, DifferentiableAt ℝ (fderiv ℝ (LocalRoof.envelope (Ω c) H x r)) z →
        Tendsto (fun j => fderiv ℝ (fderiv ℝ (p j)) z) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ (LocalRoof.envelope (Ω c) H x r)) z))) ∧
      ∀ᶠ j in atTop, ∃ (F : Y → ℝ) (C : Forms n Y), Endpoint Ω F ∧
        (∀ y, w y ≤ F y ∧ F y < min (u y) (v y)) ∧ Kahler C ∧
        (∀ (d : Patch n Y) z, z ∈ d.dom → ∀ a b,
          C d z a b = Ω d z a b + ddc F d z a b) ∧
        ∀ z ∈ ball x r, C c z = roofForm (Ω c z) (fderiv ℝ (fderiv ℝ (p j)) z) := by
  have h₄ : ball x (4*r) ⊆ c.dom := ball_subset_closedBall.trans hdom
  have h₃ : ball x (3*r) ⊆ c.dom :=
    (ball_subset_ball (by linarith : 3*r ≤ 4*r)).trans h₄
  have hΩ := (hu.base.1 c).1
  have law := LocalRoof.envelope_hessian_ae (coordHaar n)
    (u := u ∘ c.param) (v := v ∘ c.param) (hΩ.continuousOn.mono h₄) hf reg hH
    ((hu.smooth.2 c).mono h₃) ((hv.smooth.2 c).mono h₃)
  obtain ⟨p,hp,ht,⟨M,hM⟩,ht',hpos⟩ :=
    LocalRoof.roof_approximation (coordHaar n) hr (hΩ.continuousOn.mono h₃)
      (fun z hz => ((hu.base.1 c).2.2 z (h₃ hz)).2.2.1) reg law
  obtain ⟨hle,hg⟩ := global_realizations hu hv hw hgap c x hr hd h₄ _ hU ho hi p
    (fun j => (hp j).contDiffOn) (fun j z hz => hpos j z (ball_subset_closedBall hz))
    (ht.mono ball_subset_closedBall)
  have sub : ball x r ⊆ closedBall x ((5/2)*r) :=
    (ball_subset_ball (by linarith : r ≤ (5/2)*r)).trans ball_subset_closedBall
  exact ⟨law, hle, p, M, fun j => (hp j).contDiffOn, fun j z hz => hM j z (sub hz),
    fun z hz => ht' z (sub hz), hg⟩

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end