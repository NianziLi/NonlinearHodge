import ComplexFiberBundle.Geometry.Mabuchi.BBKernelData

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology NNReal
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

/-- The local kernel statement with a buffer in the spatial variable.
All regularity hypotheses concern the unscaled weight. -/
def LocalKernelLimit (n : ℕ) : Prop :=
  ∀ (z : Coord n) (r : ℝ), 0 < r → ∀ φ : StripPoint n → ℝ,
    ContinuousOn φ (Icc (0:ℝ) 1 ×ˢ closedBall z (2*r)) →
    (∀ ε : ℝ, 0 < ε → ∃ H : StripPoint n → ℝ,
      (∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z (2*r), |H p - φ p| ≤ ε) ∧
      ∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z (2*r), ∀ᶠ q in 𝓝 p,
        ContDiffAt ℝ ∞ H q ∧ ∀ a b w, 0 ≤ mixedValue 0 H q a b w) →
    (∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ closedBall z (2*r),
      DifferentiableAt ℝ (fun w => φ (t,w)) x ∧
      ∀ y ∈ closedBall z (2*r),
        |φ (t,y) - φ (t,x) - fderiv ℝ (fun w => φ (t,w)) x (y-x)| ≤ C * ‖y-x‖^2) →
    (∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z r, goodPoint φ p →
      DifferentiableAt ℝ (fderiv ℝ (fun w => φ (p.1,w))) p.2) →
    (∀ p ∈ Icc (0:ℝ) 1 ×ˢ closedBall z r, goodPoint φ p →
      ∀ v, 0 ≤ curv (fun w => φ (p.1,w)) p.2 v (Complex.I • v)) →
    Nonempty (KernelData φ (closedBall z r))

/-- Uniform approximation by smooth weights supplies the required
continuity of the local weight all the way to the two time faces. -/
theorem strip_weight_continuous {n : ℕ} {φ : StripPoint n → ℝ} {S : Set (StripPoint n)}
    (hs : ∀ ε : ℝ, 0 < ε → ∃ H : StripPoint n → ℝ,
      (∀ p ∈ S, |H p - φ p| ≤ ε) ∧ ∀ p ∈ S, ∀ᶠ q in 𝓝 p,
        ContDiffAt ℝ ∞ H q ∧ ∀ a b w, 0 ≤ mixedValue 0 H q a b w) :
    ContinuousOn φ S := by
  intro p hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨H,hH,hc⟩ := hs (ε / 3) (by positivity)
  have hd : ContinuousWithinAt H S p :=
    (hc p hp).self_of_nhds.1.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp hd (ε / 3) (by positivity)]
    with q hq he
  have h₁ := dist_triangle (φ q) (H q) (φ p)
  have h₂ := dist_triangle (H q) (H p) (φ p)
  rw [dist_comm (φ q) (H q),Real.dist_eq (H q) (φ q)] at h₁
  rw [Real.dist_eq (H p) (φ p)] at h₂
  linarith only [h₁,h₂,hH q hq,hH p hp,he]

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
