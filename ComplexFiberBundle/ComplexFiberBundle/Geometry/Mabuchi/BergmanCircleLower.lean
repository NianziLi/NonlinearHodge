import ComplexFiberBundle.Geometry.Mabuchi.BergmanDiskMaximum
import ComplexFiberBundle.Geometry.Mabuchi.BergmanPoisson

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman
set_option maxHeartbeats 2400000

theorem circle_of_lower {f : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (closedBall 0 r))
    (h : ∀ z ∈ ball (0:ℂ) r, ∃ g : ℂ → ℝ, ContDiffAt ℝ 2 g 0 ∧
      0 ≤ leviT g 0 ∧ g 0 = f z ∧ ∀ᶠ t in 𝓝 (0:ℂ), g t ≤ f (z+t)) :
    f 0 ≤ Real.circleAverage f 0 r := by
  obtain ⟨P,hP,h0,he,ha⟩ := poisson_extension hr hc
  rw [← h0]
  exact lower_circle_aux hr hc h hP he ha

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end