import ComplexFiberBundle.Geometry.Mabuchi.BergmanWeakSmooth
import ComplexFiberBundle.Geometry.Mabuchi.BergmanAdjoint

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ComplexConjugate
open ComplexFiberBundle.Analysis.Elliptic.Bessel
namespace ComplexFiberBundle.Geometry.Mabuchi.Bergman

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback

variable {n : ℕ} {φ : Coord n → ℝ} {f : Coord n → ℂ}

/-- The smooth representative of a weak null vector satisfies the weighted
complex Laplace equation pointwise. -/
theorem weak_regular (hp : ContDiff ℝ ∞ φ)
    (hf : MemLp f 2 (volume.withDensity (fun z => ENNReal.ofReal (weight φ z))))
    (he : ∀ g : Coord n → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ z, f z * conj (laplacian φ g z) * (weight φ z : ℂ)) = 0) :
    ∃ F : Coord n → ℂ, ContDiff ℝ ∞ F ∧ f =ᵐ[volume] F ∧ ∀ z, laplacian φ F z = 0 := by
  obtain ⟨F,hF,h⟩ := weak_smooth hp hf he
  refine ⟨F,hF,h,weak_smooth_laplacian φ F hp hF ?_⟩
  intro g hg hc
  refine Eq.trans (integral_congr_ae ?_) (he g hg hc)
  filter_upwards [h] with z hz
  rw [hz]

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
