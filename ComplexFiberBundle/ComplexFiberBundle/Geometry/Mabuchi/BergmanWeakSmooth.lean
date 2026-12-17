import ComplexFiberBundle.Geometry.Mabuchi.BergmanProjection
import ComplexFiberBundle.Geometry.Mabuchi.WeightedLocalization
import ComplexFiberBundle.Geometry.Mabuchi.BergmanExpansion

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

/-- A weighted square-integrable weak null vector has a smooth representative
on the entire coordinate space. -/
theorem weak_smooth (hp : ContDiff ℝ ∞ φ)
    (hf : MemLp f 2 (volume.withDensity (fun z => ENNReal.ofReal (weight φ z))))
    (he : ∀ g : Coord n → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ z, f z * conj (laplacian φ g z) * (weight φ z : ℂ)) = 0) :
    ∃ F : Coord n → ℂ, ContDiff ℝ ∞ F ∧ f =ᵐ[volume] F := by
  let u := fun z => f z * (weight φ z : ℂ)
  have hw (g : Coord n → ℂ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      (∫ z, u z * conj (laplacian φ g z)) = 0 := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (he g hg hc)
    exact mul_right_comm _ _ _
  apply glue_weighted hp
  exact regular_from_expansion volume (realBasis n) u (laplacian φ)
    (fun _ hc hk => localized_memLp hp hf hc hk) hw (fun _ hc hk => product_expansion hp hc hk)

end ComplexFiberBundle.Geometry.Mabuchi.Bergman
end
